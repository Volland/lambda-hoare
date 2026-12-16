# lh-workspace Specification

## Purpose
The pinned workspace of λHoare (the `lambda-hoare` Lake package with LHL and lean-elpi, the `rust/` sub-package) and the six spikes S1–S6. Each spike answers one question the plan depends on and records its answer as a decision before the next milestone starts.

## Requirements

### Requirement: Pinned workspace build
The root Lake package `lambda-hoare` SHALL use toolchain `leanprover/lean4:v4.35.0`. It SHALL require LHL from `github.com/facebookresearch/leanified-hoare-logic` at commit `1cd8c69c00f9295cbe2bd82861cafbd2684ea480` and lean-elpi at tag `v0.4.6`, with both revisions pinned in `lake-manifest.json` and no Mathlib. `lake build` SHALL succeed from a clean clone, and one Lean file SHALL import both `LHL` and `Elpi` (spike S1).

#### Scenario: Both libraries import in one file
- **WHEN** `lake env lean spikes/S1/Imports.lean` checks a file containing `import LHL` and `import Elpi`, followed by `#check @LHL.Interp.not_holds_of_runRefutes` and an `#elpi` query that succeeds
- **THEN** the file checks with no error
- **AND** `lake build` exits with status 0

#### Scenario: Revisions are pinned
- **WHEN** `lake-manifest.json` is read after `lake update`
- **THEN** the LHL entry's `rev` is `1cd8c69c00f9295cbe2bd82861cafbd2684ea480` and the lean-elpi entry's `inputRev` is `v0.4.6`
- **AND** the lean-elpi entry's `rev` equals the commit recorded for `v0.4.6` in tg.md/decisions.md, so a moved tag fails the check
- **AND** no package named `mathlib` appears

#### Scenario: Incompatible toolchains are recorded, not patched
- **WHEN** S1 fails because LHL and lean-elpi need different toolchains, or one of them does not build on 4.35.0
- **THEN** `tg.md/decisions.md` gains a decision that names the failing package and its error and chooses a remedy (a lean-elpi release on 4.35.0, or a different pin)
- **AND** no file of LHL is modified to make the build pass

### Requirement: Rust sub-package skeleton
The repository SHALL contain `rust/lakefile.lean`, which declares the Lake package `lambda-hoare-rust` and requires the root package by relative path. It SHALL also contain an empty Cargo workspace `rust/Cargo.toml` whose members are `crates/cargo-lh` and `crates/lh-spec`. Track A SHALL build without any Rust toolchain installed.

#### Scenario: Track A builds without Rust
- **WHEN** `lake build` runs at the root on a machine with no `cargo` on the `PATH`
- **THEN** it succeeds
- **AND** `cd rust && lake build` also succeeds and sees the `LambdaHoare` namespace

#### Scenario: Empty Cargo workspace checks
- **WHEN** `cargo check --workspace` runs in `rust/` on stable Rust
- **THEN** it succeeds, and each crate root holds `#![forbid(unsafe_code)]`

### Requirement: Spike outcomes are recorded
Each spike S1–S6 SHALL end with a record. The record is a section in `tg.md/decisions.md`: either a new decision with its chosen and rejected options, or an amendment of an existing decision that says "confirmed" or "switched". When the spike measures something, the record also includes `bench/results/S<n>.json`. A spike that fails SHALL record the fallback it chooses as a decision. It SHALL NOT be retried with a weakened question.

#### Scenario: Successful spike is recorded
- **WHEN** S4 prints the reflected `Cmd` tree of `LHL.Examples.arrayMax`
- **THEN** `tg.md/decisions.md` holds a section for the unfolding route with `Status: accepted` and a `motivated_by::` edge to [[decisions#Two layers in ELPI over the LHL kernel]]
- **AND** the matching task in `openspec/changes/m0-spikes/tasks.md` is ticked

#### Scenario: Failed spike switches the plan
- **WHEN** a spike's "done when" condition (HANDOVER §8, M0 table) is not met
- **THEN** a decision records the switch: its `<option>` for the original route is marked `outcome="rejected"` and the fallback `outcome="chosen"`, and a `supersedes::` edge points to any decision it replaces
- **AND** the affected later change (`m1-execution-layer`, `m2-refutations` or `r1-llbc-semantics`) is listed in that decision as needing an update

#### Scenario: Measurements are machine-readable
- **WHEN** a spike writes `bench/results/S<n>.json`
- **THEN** the file holds a JSON object with keys `spike`, `lean_toolchain`, `lhl_rev`, `lean_elpi_rev`, `machine` and `runs`, with its keys sorted
- **AND** each run gives a `name`, `wall_ms` and, for Lean elaboration, `heartbeats`

### Requirement: Reflection route for LHL types
Spike S2 SHALL find out whether `deriving instance Elpi for` works on LHL's types, which are declared in another package. The types are `LHL.Var`, `LHL.GVar`, `LHL.GAVar`, `LHL.PName`, `LHL.IntBinOp`, `LHL.IntUnOp`, `LHL.IntCmpOp`, `LHL.BvUnOp`, `LHL.BvBinOp`, `LHL.BvCmpOp`, `LHL.Expr`, `LHL.BExpr`, `LHL.Cmd`, `LHL.Proc` and `LHL.Program` (all in `LHL/Core.lean`). S2 SHALL record either "derive" or "reflect by hand in `elpi/lh_reflect.elpi`" as a decision.

#### Scenario: Derived reflection round-trips arrayMaxBody
- **WHEN** the derived instances encode `LHL.Examples.arrayMaxBody` to an ELPI term and decode it back
- **THEN** the decoded value is equal to the original, checked by `#guard` with `LHL.Cmd`'s `DecidableEq`

#### Scenario: Constructor names stay distinct
- **WHEN** the derived ELPI signatures are listed
- **THEN** constructors that share a short name in different LHL types stay distinct ELPI constants. Examples: `IntBinOp.add` and `BvBinOp.add`, `BvUnOp.not` and `BExpr.not`, `Cmd.ret` and `Exit.ret`.
- **AND** if they do not, S2 records "reflect by hand" with the clash as its reason

#### Scenario: Lean value wins on round-trip disagreement
- **WHEN** a round trip of any program from `LHL/Examples/Programs.lean` yields a value different from the original
- **THEN** the derived route is rejected, a regression test with that program is kept, and the decision says "reflect by hand"

### Requirement: Kernel reduction is measured
Spike S3 SHALL measure the wall time and heartbeats of kernel reduction for two things. The first is the side condition `LHL.Interp.runRefutes (LHL.Interp.run n …) bad = true` of `LHL.Interp.not_holds_of_runRefutes` (`LHL/Interp/Sound.lean:345`), closed by `decide`, `rfl` and `decide +kernel` at growing fuel and array sizes. The second is `rfl` on `LHL.evalExpr` premises inside an `LHL.WP.WpD` term. S3 SHALL write the numbers to `bench/results/S3.json` and record D5 as confirmed or switched.

#### Scenario: arrayMaxBuggy refutation is timed
- **WHEN** S3 elaborates `¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy` as `LHL.Interp.not_holds_of_runRefutes (n := 10) (hs := [])` with the entry state `n = 1, a = [-1]`, as `LHL/Examples/WP.lean:374` does, once with each of `decide`, `rfl` and `decide +kernel`
- **THEN** `bench/results/S3.json` holds one run per tactic and fuel, with `wall_ms` and `heartbeats`
- **AND** the same runs are repeated at fuel 100 and 1000 and with input arrays of length 1, 4 and 16

#### Scenario: Evaluation facts inside a WpD term are timed
- **WHEN** S3 builds `LHL.WP.WpD.lassign (v := σ.loc ⟨"i"⟩ + 1) rfl hQ` for the command `"i" ::= V "i" + 1` with `σ` a variable, and a ten-command sequence of such steps
- **THEN** the elaboration and kernel-check times of both terms are in `bench/results/S3.json`

#### Scenario: S3 refutation theorem is axiom-clean
- **WHEN** `#print axioms` runs on the S3 refutation theorem
- **THEN** it lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them, and no `sorryAx` or `Lean.ofReduceBool`

#### Scenario: A switch keeps refutations inside every arm
- **WHEN** S3 finds kernel reduction too slow and switches D5 to explicit `LHL.BigStep` derivations
- **THEN** the decision records that `LHL.BigStep.*` constructors are in `proof_forbidden_constants` of `arms/wp.json`, `arms/hoare.json` and `arms/vcgen.json`. It therefore states that explicit derivations serve the opsem arm and λHoare's own theorems only, and that benchmark refutations keep the interpreter route.

### Requirement: Program unfolding inside an ELPI tactic
Spike S4 SHALL show that an ELPI query can unfold a named LHL program to constructors and print the reflected command tree as a golden `#guard_msgs` test. The query reads the program with a `{{ }}` quotation and `lean.whnf` (or `lean.env.find` and repeated `lean.whnf`).

#### Scenario: arrayMax unfolds to constructors
- **WHEN** the S4 query reflects `{{LHL.Examples.arrayMax}}`
- **THEN** it prints the body of `main` as an ELPI tree headed `seq (lassign "m" (aread "a" (lit 0))) …`, in the AST of `elpi/lh_ast.elpi`
- **AND** no notation helper from `LHL.Notation` and no `OfNat.ofNat` remains in the printed tree

#### Scenario: Integer literals are normalised
- **WHEN** the query reflects `LHL.Examples.arrayMaxBuggy`, `LHL.Examples.clampProg` (literal `255`) and a program with a negative literal
- **THEN** every literal prints as an ELPI integer (`0`, `255`, `-1`), whatever Lean form (`OfNat.ofNat`, `Int.ofNat`, `Int.negSucc`, `Neg.neg`) it unfolded to

#### Scenario: Reflected tree agrees with the Lean program
- **WHEN** the reflected tree of any program in `LHL/Examples/Programs.lean` differs from the tree S2 decodes for the same program
- **THEN** the Lean value is taken as correct, the unfolding clauses are fixed, and a regression test with that program is added

### Requirement: Charon extraction of safe functions
Spike S5 SHALL run Charon, pinned in `rust/charon-version` to one version and one nightly toolchain, on three safe functions and commit their LLBC JSON under `rust/tests/charon/`. The functions are a loop over a slice, a `match` on an enum, and an update through `&mut`. S5 SHALL record as a decision whether `#[lh::requires(…)]` and `#[lh::ensures(…)]` attributes on those functions appear in the output, and through which mechanism.

#### Scenario: Three functions are extracted
- **WHEN** Charon runs on a crate with `fn sum(xs: &[u32]) -> u32 { let mut s = 0; for x in xs { s += *x; } s }`, `enum Shape { Square(u32), Rect(u32, u32) }` with `fn area(s: &Shape) -> u32 { match s { Shape::Square(a) => a * a, Shape::Rect(w, h) => w * h } }`, and `fn bump(x: &mut i32) { *x += 1; }`
- **THEN** `rust/tests/charon/s5.llbc` exists, is valid JSON, and contains an LLBC function declaration for each of `sum`, `area` and `bump`

#### Scenario: Overflow checks are explicit
- **WHEN** the LLBC body of `bump` is inspected
- **THEN** the addition appears with an explicit overflow check that panics, as Charon desugars it, and S5's record names the LLBC constructor that carries it

#### Scenario: Attribute survival is recorded
- **WHEN** the three functions carry `#[lh::requires(…)]`/`#[lh::ensures(…)]`, tried three ways: as tool attributes registered with `#![register_tool(lh)]` under Charon's nightly, as `lh-spec` proc-macro attributes that expand to nothing, and as `#[doc]`-carried text
- **THEN** a decision records, for each way, whether the attribute text is present in the LLBC item metadata

#### Scenario: Dropped attributes select the syn fallback
- **WHEN** no way keeps the attributes in the LLBC output
- **THEN** the decision amends [[decisions#Prusti-style contracts with a Lean escape hatch]]: `cargo lh` reads the attributes from source with `syn`, for specs only, and `r2-rust-translator` is listed as needing an update

### Requirement: LF export of an LLBC fragment
Spike S6 SHALL write an `#lf` signature for a small LLBC fragment (`let` as a HOAS binder, `match` on an enum, `Box`, assignment through `&mut`) with a big-step evaluation judgment whose outcome is a value or a panic. S6 SHALL export it with `lf_export` and prove one program safe in the kernel. If any step fails, a decision SHALL switch Track B to a hand-written Lean deep embedding.

#### Scenario: Fragment exports to Lean inductive families
- **WHEN** `lf_export` runs on the S6 signature
- **THEN** Lean accepts the exported inductive families: syntax indexed by scope (`Exp : Nat → Type`) and an evaluation relation over an explicit context, as lean-elpi's *Well-scoped export with explicit contexts* prescribes
- **AND** the size (lines, constructors) of the exported file is recorded in `bench/results/S6.json`

#### Scenario: One program is proved safe
- **WHEN** `lf_certify` runs on the evaluation of `enum Opt { None, Some(Box<i32>) }` with `fn reset(o: &mut Opt) { match o { Opt::Some(b) => { let z = 0; **b = z; } Opt::None => {} } }`, applied to `Opt::Some(Box::new(5))`
- **THEN** the kernel accepts a theorem that this evaluation ends in a value, not a panic, with the box holding `0`
- **AND** a second theorem, proved in Lean by case analysis on the exported family, states that every outcome of that evaluation is a value. This shows that the exported families support inversion, which R3 needs.

#### Scenario: S6 theorems are axiom-clean
- **WHEN** `#print axioms` runs on both S6 theorems
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them

#### Scenario: Failure switches Track B to a Lean deep embedding
- **WHEN** the signature cannot express the fragment, `lf_export` fails, or the kernel rejects the certificate
- **THEN** a decision supersedes the chosen option of [[decisions#Rust semantics as an LF signature on LLBC]], chooses its deferred option `lean-deep` (a hand-written Lean deep embedding mirrored rule by rule in ELPI) and names the failing step
- **AND** [[constraints#Rust semantics is the exported signature]] is amended to name the hand-written file as the Track B trusted base, pending the human's review
