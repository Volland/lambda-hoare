## 1. Before code

- [x] 1.1 Read S5's findings: the pinned Charon version, its flags, the JSON of the three functions under `rust/tests/charon/`, and whether `lh::*` attributes survive (`Attribute::Unknown`, `IsContract`, `HasContract`). Update D-R2.4 and the specs if they do.
- [x] 1.2 Confirm the JSON shapes in the design (`charon_version`/`translated`, `Statement.kind`, externally tagged enums, `PlaceKind::Projection` as a pair, `Use(Operand, WithRetag)`) on the pinned version; fix the clauses' expected shapes
- [x] 1.3 Record D-R2.1 to D-R2.5 as `type: Decision` sections in `tg.md/decisions.md` with `motivated_by::` edges as in the design. Amend [[decisions#Prusti-style contracts with a Lean escape hatch]] (specs read from source) and [[decisions#Rust scope is real crates]] (monomorphic instances only).

## 2. Rust crates

- [x] 2.1 `rust/crates/lh-spec`: proc-macro attributes `requires`, `ensures`, `requires_lean`, `ensures_lean` that return the item unchanged; edition 2024, `#![forbid(unsafe_code)]`; `// @tg: implements:: [[openspec:rs-contracts#Spec attributes expand to nothing]]`
- [x] 2.2 `cargo-lh` skeleton: `extract`, `translate`, `check` subcommands, `--fn`, `--message-format json`; `thiserror` in the library, `anyhow` only in `main`; `// @tg: implements:: [[openspec:rs-translator#cargo lh command line]]`
- [x] 2.3 Charon subprocess with the pinned version check; `// @tg: implements:: [[openspec:rs-translator#Pinned Charon extraction]]`
- [x] 2.4 Generic JSON → ELPI term mapping over `serde_json::Value` (arbitrary precision); `// @tg: implements:: [[openspec:rs-translator#Lossless JSON terms]]`
- [x] 2.5 Source reader: `syn` parse at Charon spans, `lh::*` attributes, macro-generated items refused; `// @tg: implements:: [[openspec:rs-contracts#Specs read from source]]`
- [x] 2.6 Spec parser: Rust expression subset plus `==>`, `old`, `result`, `forall`, `exists`; errors with spans; `// @tg: implements:: [[openspec:rs-contracts#Spec expression language]]`
- [x] 2.7 Lean output: `scripts/gen-rs-printer.py` (stdlib, `python3 -I`) generates the LF-object printer from `lh_rs_sig.elpi`; per-function `Image/<f>.lean`, `Spec/<f>.lean`, `Names.lean`; run `lake env lean`; `// @tg: implements:: [[openspec:rs-translator#Lean image output]]`

## 3. ELPI clauses

- [x] 3.1 `rust/elpi/lh_rs_translate.elpi`: `j.*` JSON types; `pred` declarations with modes; places and projections (`Local`, `Deref`, `Field`, `Index`, `PtrMetadata`)
- [x] 3.2 Operands, constants (`ConstantExprKind::{Bool, Integer, Adt}`, `IntegerValue::{Signed, Unsigned}` as bit patterns), rvalues and `BinOp`/`UnOp` with `OverflowMode`
- [x] 3.3 Statements, blocks, `SwitchData`, loops, `Assert` with `BuiltinAssertKind`, calls (`FnOperand::Regular`), and the function table from `fun_decls` (bodies vs opaque)
- [x] 3.4 Refusal clauses for every constructor outside R1; `unknown Charon form` fallback; `scripts/check-rs-translator.py`. Annotate: `% @tg: implements:: [[openspec:rs-translator#One clause per Charon constructor]]` at file head and `% @tg: implements:: [[openspec:rs-translator#Unsupported constructs fail closed]]` above the refusals
- [x] 3.5 `rust/elpi/lh_rs_spec.elpi`: spec AST → `Contract` terms with views, `ValsLen`/`ValsNth`, `Int.bmod` for signed values, quantifiers as Lean binders; `% @tg: implements:: [[openspec:rs-contracts#Spec translation to Contract]]`
- [x] 3.6 Escape hatch: verbatim `requires_lean`/`ensures_lean` text bound to parameter views; `% @tg: implements:: [[openspec:rs-contracts#Lean escape hatch]]`

## 4. Conformance hook

- [x] 4.1 Point R1's `rust/tests/conformance/run.py` at R2's images when present; record which image files were used; `# @tg: implements:: [[openspec:rs-translator#Translation conformance]]`

- [x] 4.2 Spec conformance: the macro crate also emits a Rust evaluator for each quantifier-free spec; `run.py` compares it with `decide` on the generated `Contract` per input; spec report for quantified specs; `# @tg: implements:: [[openspec:rs-contracts#Generated contracts are checked against the source spec]]`

## 5. Tests

- [x] 5.0 `# @tg: verifies:: [[openspec:rs-contracts#Generated contracts are checked against the source spec#A mistranslated comparison is caught]]` (mutated fixture), `# @tg: verifies:: [[openspec:rs-contracts#Generated contracts are checked against the source spec#Quantified spec shown for review]]`

- [x] 5.1 `rust/crates/cargo-lh/tests/extract.rs`: `// @tg: verifies:: [[openspec:rs-translator#Pinned Charon extraction#Extract the S5 crate]]`, `// @tg: verifies:: [[openspec:rs-translator#Pinned Charon extraction#Wrong Charon version is refused]]`
- [x] 5.2 `// @tg: verifies:: [[openspec:rs-translator#Lossless JSON terms#u128 constant survives]]`
- [x] 5.3 `rust/tests/Translate/Clauses.lean` (`#guard_msgs` golden tests): `-- @tg: verifies:: [[openspec:rs-translator#One clause per Charon constructor#Assign with a move is translated]]`; script test `# @tg: verifies:: [[openspec:rs-translator#One clause per Charon constructor#Coverage check names a missing constructor]]`
- [x] 5.4 `// @tg: verifies:: [[openspec:rs-translator#Unsupported constructs fail closed#Inline assembly is refused]]`, `// @tg: verifies:: [[openspec:rs-translator#Unsupported constructs fail closed#Still-generic item is refused]]`
- [x] 5.5 `// @tg: verifies:: [[openspec:rs-translator#Lean image output#Image of incr elaborates]]`
- [x] 5.6 `# @tg: verifies:: [[openspec:rs-translator#Translation conformance#Translated images agree with rustc and Miri]]`, `# @tg: verifies:: [[openspec:rs-translator#Translation conformance#Reference wins against a translator bug]]` (mutated clause fixture)
- [x] 5.7 `// @tg: verifies:: [[openspec:rs-translator#cargo lh command line#JSON diagnostics]]`, `// @tg: verifies:: [[openspec:rs-translator#cargo lh command line#Crate hygiene]]` (CI step)
- [x] 5.8 `// @tg: verifies:: [[openspec:rs-contracts#Spec attributes expand to nothing#Annotated crate builds on stable]]`
- [x] 5.9 `// @tg: verifies:: [[openspec:rs-contracts#Specs read from source#Attributes found at Charon's span]]`, `// @tg: verifies:: [[openspec:rs-contracts#Specs read from source#Macro-generated function is refused]]`
- [x] 5.10 `// @tg: verifies:: [[openspec:rs-contracts#Spec expression language#Quantified postcondition parses]]`, `// @tg: verifies:: [[openspec:rs-contracts#Spec expression language#Unknown identifier is an error]]`
- [x] 5.11 `rust/tests/Translate/Specs.lean`: `-- @tg: verifies:: [[openspec:rs-contracts#Spec translation to Contract#Contract of get]]`, `-- @tg: verifies:: [[openspec:rs-contracts#Spec translation to Contract#old and the exit view of a mutable borrow]]`
- [x] 5.12 `-- @tg: verifies:: [[openspec:rs-contracts#Lean escape hatch#Raw Lean postcondition]]`, `// @tg: verifies:: [[openspec:rs-contracts#Lean escape hatch#Ill-typed raw Lean is reported at its span]]`
- [x] 5.13 `rust/tests/Axioms.lean`: R2 adds no theorems; add a `#guard_msgs` check that every generated `Image`/`Spec` file declares only `def`s, with no `axiom`, `theorem` or `sorry`

## 6. Docs and graph

- [x] 6.1 `rust/docs/translator.md` (anchors used by diagnostics: `#unsupported`, `#generic`, `#specs`) and `rust/docs/contracts.md` (the spec language with examples)
- [x] 6.2 Add a `tg.md/rust-translator.md` section explaining `rs-translator` and `rs-contracts`, with `openspec: [rs-translator, rs-contracts]` in its frontmatter
- [x] 6.3 Update `changes#R2 — Translator and contracts` in `tg.md/changes.md`: status `applied`, `cites::` edges for the decisions realized, including D-R2.x
- [x] 6.4 Record the measurements in `bench/results/R2.json`

## 7. Validation

- [x] 7.1 `cargo fmt --check`, `cargo clippy -- -D warnings`, `cargo test` in `rust/crates`; `cargo miri test` in `rust/examples/s5`
- [x] 7.2 `lake build` and `lake test` in `rust/`; `python3 -I scripts/check-rs-translator.py`; `python3 -I scripts/check-rs-mirror.py`
- [x] 7.3 `openspec validate r2-rust-translator --strict`, `tg check`, `tg ontology check`, `tg trace rs-translator --gaps`, `tg trace rs-contracts --gaps`; close every gap
- [x] 7.4 `CHANGELOG.md` entry: translator coverage, refusals, `cargo lh` usage, conformance counts

Alignment note (2026-12-18, owner's decision): the specs and design now match R1 as built and S5's recorded attribute route.
- Scenarios use R1's constructors (`pl_local`, unary numerals, `Fntable`).
- Images define `<f>.table`, `<f>.id` and `<f>.image`.
- Crate functions get a `Spec` over `Arg`s, with numbers read through new views in `Statement.lean` (a MODIFIED `Statement file` requirement, cap 150 lines).
- Attributes come from Charon's output: D-R2.4 is superseded, task 2.5 reads `attr_info`, and `use lh_spec as lh` is gone.

Completion note (2026-12-18): all tasks are done.
- Deviations, recorded as decisions in `tg.md/decisions.md`:
  - 2.2: no `anyhow` (it is not in the offline cache); `main` maps the library's `thiserror` errors to exit codes.
  - 2.5: specs are read from Charon's `attr_info`, per the alignment note.
  - 3.5: the output is a `Spec` with numeric views, not a `Contract` with `ValsLen`/`ValsNth`.
  - 4.2: `cargo lh` emits the Rust evaluators (`spec_eval.rs`), not the macro crate, since it holds the parsed spec and Charon's parameter types.
  - ELPI runs in the compiled `lh-rs` executable, not through a Rust binding.
- Finding: with overflow checks on, Charon emits `hi - lo` as a call to `sub_with_overflow`, so the translator mutation scenario names that clause instead of `BinOp::Sub`.
- Conformance on seed 0: 1712 of 1712 inputs agree on the translated images, and 1765 of 1765 spec-clause checks agree. This is not a proof of adequacy.
- The owner reviews the `Statement.lean` extension (numeric views, 139 lines).
