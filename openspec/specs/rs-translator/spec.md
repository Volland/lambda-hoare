# rs-translator Specification

## Purpose

The untrusted path from a Cargo crate to its Rust image: the pinned Charon run, the generic JSON-to-ELPI mapping, the ELPI translator clauses, the refusals, the generated Lean files, and the `cargo lh` command line with its structured errors.

## Requirements

### Requirement: Pinned Charon extraction
`cargo lh extract` SHALL run only the Charon version and nightly pinned by spike S5, as a subprocess, with `--monomorphize`, `--no-dedup-serialized-ast` and `--start-from` for the selected functions. It SHALL refuse an output whose `charon_version` differs from the pin, naming both versions.

#### Scenario: Extract the S5 crate
- **WHEN** `cargo lh extract` runs in `rust/examples/s5`
- **THEN** it writes `target/lh/s5_conformance.llbc` and prints the pinned Charon version and the functions extracted (`sum_slice`, `get_or_zero`, `incr`)

#### Scenario: Wrong Charon version is refused
- **WHEN** `cargo lh translate` is given an LLBC file whose `charon_version` is not the pin
- **THEN** it exits with code 2 and an error `charon version mismatch: file <v>, pinned <pin>`

### Requirement: Lossless JSON terms
`cargo lh` SHALL map Charon's JSON to ELPI terms (`j.obj`, `j.pr`, `j.arr`, `j.str`, `j.num`, `j.true`, `j.false`, `j.null`) with no knowledge of Charon's types. Integers SHALL be kept exactly, including `u128` values above `2^64`, and object keys in file order.

#### Scenario: u128 constant survives
- **WHEN** the image of `fn big() -> u128 { 340282366920938463463374607431768211455 }` is translated
- **THEN** the image contains `v_int u128` with the 128-bit pattern of all ones (128 `k1` bits)

### Requirement: One clause per Charon constructor
`rust/elpi/lh_rs_translate.elpi` SHALL contain, for each Charon constructor in R1's coverage table, a clause headed `% <Charon constructor> — <file>:<line>` that builds the matching R1 LF object. `scripts/check-rs-translator.py` SHALL fail when a constructor of the pinned Charon is neither translated nor refused.

#### Scenario: Assign with a move is translated
- **WHEN** the translator reads `{"Assign":[{"kind":{"Local":2},…},{"Use":[{"Move":{"kind":{"Local":1},…}},"No"]}]}`
- **THEN** it yields `s_assign (pl_local (s (s z))) (rv_use (op_move (pl_local (s z))))`

#### Scenario: Coverage check names a missing constructor
- **WHEN** the clauses for `SwitchScrutinee::Discriminant` are removed
- **THEN** `check-rs-translator.py` exits non-zero naming `SwitchScrutinee::Discriminant`

### Requirement: Unsupported constructs fail closed
A construct outside R1 SHALL stop translation of its function with an `unsupported` error naming the Charon constructor, the function and the source span. A JSON form with no clause SHALL stop it with `unknown Charon form <key>`. No clause SHALL map an unknown form to another statement.

#### Scenario: Inline assembly is refused
- **WHEN** `cargo lh translate` meets `StatementKind::InlineAsm` in a function with `core::arch::asm!` (in a test crate that allows `unsafe`)
- **THEN** the report has `{"stage":"translate","charon_ctor":"StatementKind::InlineAsm",…}` and no image is written for that function

#### Scenario: Still-generic item is refused
- **WHEN** a function remains generic after `--monomorphize`
- **THEN** the error is `generic item not monomorphised: <name>` with its span

### Requirement: Lean image output
`cargo lh translate` SHALL write, per function `f`, `rust/out/<crate>/Image/<f>.lean` defining `<f>.table : LambdaHoare.Rust.Llbc.Fntable`, `<f>.id : LambdaHoare.Rust.Llbc.Num` and `<f>.image : LambdaHoare.Rust.Image` (for `#lh_rs_run`), plus `Names.lean` mapping Rust paths to ids. Output SHALL be deterministic. Each file SHALL elaborate with `lake env lean` against the export, and a failure SHALL be reported as a translator bug with the file and position.

#### Scenario: Image of incr elaborates
- **WHEN** `cargo lh translate --fn incr` runs on `rust/examples/s5`
- **THEN** `rust/out/s5_conformance/Image/incr.lean` elaborates and two runs produce byte-identical files

### Requirement: Translation conformance
Every translated function listed in `lh.toml` SHALL pass R1's differential conformance against `rustc` and Miri. On a disagreement the reference wins: the fix changes translator clauses (or R1's signature, with review), and the failing input is added as a regression test.

#### Scenario: Translated images agree with rustc and Miri
- **WHEN** conformance runs on the images R2 produced for `sum_slice`, `get_or_zero` and `incr`
- **THEN** all inputs agree, and the report names the image files used

#### Scenario: Reference wins against a translator bug
- **WHEN** the clause for checked subtraction is mistakenly mapped to addition (with overflow checks on, Charon 0.1.343 emits `hi - lo` as a call to `core::intrinsics::sub_with_overflow`, translated to `bi_subo`), and conformance runs `fn mid(lo: usize, hi: usize) -> usize { lo + (hi - lo) / 2 }`
- **THEN** conformance fails on an input such as `lo = 1, hi = 3`, printing `rustc: returned 2` and the `lh` outcome
- **AND** the fix edits `lh_rs_translate.elpi` and adds that input under `rust/tests/conformance/regressions/`

### Requirement: cargo lh command line
`cargo lh` SHALL provide `extract`, `translate` and `check` subcommands, `--fn <path>` selection and `--message-format json`. It SHALL emit one JSON object per diagnostic with `stage`, `fn`, `span`, `charon_ctor` or `rule`, `message` and `doc`. It SHALL return errors rather than panic on user input, and build on stable Rust with `#![forbid(unsafe_code)]`.

#### Scenario: JSON diagnostics
- **WHEN** `cargo lh translate --message-format json` meets an unsupported construct
- **THEN** standard output holds one JSON object per diagnostic with the fields above, and the exit code is 1

#### Scenario: Crate hygiene
- **WHEN** CI runs `cargo fmt --check`, `cargo clippy -- -D warnings` and `cargo test` in `rust/crates`
- **THEN** all pass on the stable toolchain, and `#![forbid(unsafe_code)]` is present in `cargo-lh` and `lh-spec`

### Requirement: Integer constants
A read of a `const` whose initializer is one integer literal SHALL be translated to that literal. A `static`, a constant whose initializer computes, and a constant of any other type SHALL be refused as `PlaceKind::Global`. The trusted signature SHALL NOT change.

#### Scenario: An integer constant becomes its literal
- **WHEN** `cargo lh translate` meets `x % LIMIT` with `const LIMIT: u32 = 65521`
- **THEN** the image holds the `u32` literal 65521 as the operand

#### Scenario: Statics and computed constants are refused
- **WHEN** a function reads `static START: u32 = 7`, or `const TWICE: u32 = LIMIT * 2`
- **THEN** the report names `PlaceKind::Global` with the function, and no image is written for it
