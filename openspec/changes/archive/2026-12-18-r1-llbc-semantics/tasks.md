## 1. Before code

- [x] 1.1 Read S5's pinned Charon version and S6's outcome in `tg.md/decisions.md`; if S6 switched Track B to a hand-written Lean deep embedding, rewrite this change's design for that route before any other task
- [x] 1.2 Confirm every Charon constructor name in the design's table against the pinned Charon's `charon/src/ast/bodies/{structured,bodies,expressions,places,values}.rs`; fix the table and the specs where they differ
- [x] 1.3 Record decisions D-R1.1 to D-R1.5 as `type: Decision` sections in `tg.md/decisions.md`, with `motivated_by::` edges as in the design. Record D-R1.6 as a `type: Constraint` section in `tg.md/constraints.md` with a `constrains::` edge. Amend [[decisions#Rust semantics as an LF signature on LLBC]] (no LLBC-level binders; `o_env` outcome for unanswered opaque calls) and [[constraints#Rust semantics is the exported signature]] (adds `Statement.lean`). Human review of the amendments.

## 2. LF signature (ELPI)

- [x] 2.1 `rust/elpi/lh_rs_sig.elpi`: bridges (`nat`, `add`, `sub`, `mul`, `div`, `mod`, `pow`, `land`, `lor`, `xor`, `shl`, `shr`), `eqn`, `lt` and `le` judgments, integer types and their widths — done with fixed-width bit strings instead of bridges (D-R1.2 amended)
- [x] 2.2 Values (`v_bot`, booleans, `v_int`, `v_adt`, `v_array`, `v_box`, loans, borrows), places, operands, rvalues, statements, blocks, function tables, frames, traces and states
- [x] 2.3 Judgments `read_place`, `write_place`, `end_loan`, `eval_operand` (`Copy`, `Read`, `Move`, `Const`), with stuck rules for each shape that does not fit
- [x] 2.4 `eval_rvalue`: `Use`, `Ref` (shared and mutable), `BinaryOp` in each `OverflowMode` (unsigned and biased signed), `UnaryOp` (`Not`, `Neg`, scalar `Cast`), `Discriminant`, `Aggregate` (`Adt`, `Array`), `Repeat`
- [x] 2.5 `exec` and `exec_block`: `Assign`, `StorageLive`/`StorageDead`, `Nop`, `PlaceMention`, `Drop`/`DropEmptyBox`, `Assert`, `Switch` (both scrutinee kinds, fallback), `Loop`/`Break`/`Continue`, `Panic`, `Return`, `UndefinedBehavior`
- [x] 2.6 Calls: `exec_call` for bodies in the table (new frame, arguments moved, return place local 0) and `exec_call_opaque` reading the trace, with `call_opaque_env` (empty or mismatched trace head gives `o_env`)
- [x] 2.7 `builtin_*` rules for slice `len`, `Box::new` and `wrapping_{add,sub,mul}`; `% @tg: implements:: [[openspec:rs-semantics#Structural core builtins]]`
- [x] 2.8 `#mode` on every judgment and `#total` on the four expression families; record which totality checks lean-elpi accepts — no `#mode` (decisions#LF premises are written in search order); totality moved to r1b-llbc-metatheory
- [x] 2.9 Annotate the clause blocks: `% @tg: implements:: [[openspec:rs-semantics#LLBC LF signature]]` at file head; `% @tg: implements:: [[openspec:rs-semantics#Machine integers]]` above the bridge and `binop_*` block; `% @tg: implements:: [[openspec:rs-semantics#Loans and borrows]]` above `end_loan` and `Ref`; `% @tg: implements:: [[openspec:rs-semantics#Panics and stuck states are faults]]` above the fault rules; `% @tg: implements:: [[openspec:rs-semantics#Opaque calls read a trace]]` above `exec_call_opaque`; `% @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]] {confidence: partial}` above the `#total` lines

## 3. Lean export and statement file

- [x] 3.1 `rust/LambdaHoareRust/Llbc.lean` from `lf_export llbc` inside `namespace LambdaHoare.Rust`, committed; a CI step re-exports and diffs. Annotate: `-- @tg: implements:: [[openspec:rs-semantics#Exported Lean semantics]]`
- [x] 3.2 `rust/LambdaHoareRust/Statement.lean`: `Contract`, `ExtContract`, `Safe` (one form, `Q : Outcome → Prop`, admitting `o_env`), `EntryState`, `TraceOk` (contracted events whose `pre` holds satisfy `post`), `FnHolds ext`, with docstrings, at most 120 lines. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Statement file]]` and `-- @tg: implements:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds]]`. Human review.
- [x] 3.3 `rust/LambdaHoareRust/Totality.lean`: hand proofs of the totality statements that `#total` cannot certify; annotate `-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]] {confidence: partial}` — moved to r1b-llbc-metatheory (owner, 2026-12-17)
- [x] 3.3a `rust/LambdaHoareRust/ExecFacts.lean` (untrusted, proved): `exec_deterministic`, `exec?`, `exec?_sound`, `exec?_loopfree_total`; annotate `-- @tg: implements:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]` — moved to r1b-llbc-metatheory (owner, 2026-12-17)
- [x] 3.4 `scripts/check-rs-mirror.py` (stdlib, `python3 -I`, sorted output): Charon constructor list from the pinned `generate-asts` output against the `%` headers. Annotate `# @tg: implements:: [[openspec:rs-semantics#LLBC LF signature]]`

## 4. Interpreter and certified runs

- [x] 4.1 `rust/LambdaHoareRust/Run.lean`: `#lh_rs_run` with fuel, trace and structured errors `{rule, construct, charon_ctor, state_excerpt, fuel, doc}`. Annotate `-- @tg: implements:: [[openspec:rs-conformance#Interpreter over the signature]]` — the report names the rule; rust/docs/semantics.md explains each
- [x] 4.2 Certified runs through `lf_certify llbc` in `rust/tests/Semantics.lean`. Annotate the helper `-- @tg: implements:: [[openspec:rs-conformance#Certified runs]]`
- [x] 4.3 Hand-built images (from S5's LLBC JSON, until R2) for `incr`, `div`, `w`, `sh`, `neg`, `bump`, `unbox`, `get`, `get_or_zero`, `sum_slice`, `push2`, `spin`, the stuck example and the `s_break 3` example, in `rust/tests/images/`; hand-written `vecPushExt` and `push2Spec` — written by scripts/gen-rs-images.py into rust/tests/Images.lean

## 5. Conformance

- [x] 5.1 `rust/examples/s5/` crate with the S5 functions plus `div`, `w`, `sh`, `neg`, `bump`, `unbox`, `get`, `push2`; `lh.toml` listing them; `overflow-checks = true`; `#![forbid(unsafe_code)]`, edition 2024, clippy clean
- [x] 5.2 `rust/tests/conformance/run.py`: seeded input generation, native and `cargo miri test` runs, `#lh_rs_run` runs, comparison, `bench/results/R1-conformance.json`, regression folder. Annotate `# @tg: implements:: [[openspec:rs-conformance#Differential conformance against rustc and Miri]]`

## 6. Tests

- [x] 6.1 `rust/tests/MirrorCheck.lean` or a CI step for the mirror check: `-- @tg: verifies:: [[openspec:rs-semantics#LLBC LF signature#Mirror check passes on the pinned Charon]]` and `-- @tg: verifies:: [[openspec:rs-semantics#LLBC LF signature#A constructor without a rule is reported]]` (a fixture signature missing `exec_loop_continue`)
- [x] 6.2 Export tests: `-- @tg: verifies:: [[openspec:rs-semantics#Exported Lean semantics#Committed export is up to date]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Exported Lean semantics#Export is axiom-free]]`
- [x] 6.3 Integer tests in `rust/tests/Semantics.lean`: `-- @tg: verifies:: [[openspec:rs-semantics#Machine integers#Unsigned overflow panics]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Machine integers#Signed division overflow panics]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Machine integers#Wrapping add does not fault]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Machine integers#Oversized shift and negated minimum panic]]`
- [x] 6.4 Memory tests: `-- @tg: verifies:: [[openspec:rs-semantics#Loans and borrows#Mutable borrow round trip]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Loans and borrows#Box is owned in place]]`
- [x] 6.5 Fault tests: `-- @tg: verifies:: [[openspec:rs-semantics#Panics and stuck states are faults#Out-of-bounds index is a bounds fault]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Panics and stuck states are faults#Reading a moved value is stuck, not undefined]]`
- [x] 6.6 Trace tests: `-- @tg: verifies:: [[openspec:rs-semantics#Opaque calls read a trace#Vec::push through the trace]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Opaque calls read a trace#Unanswered call is an environment outcome]]`
- [x] 6.7 Builtin tests: `-- @tg: verifies:: [[openspec:rs-semantics#Structural core builtins#Slice length is a builtin]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Structural core builtins#wrapping_add is a builtin]]`
- [x] 6.8 Statement tests: `-- @tg: verifies:: [[openspec:rs-semantics#Statement file#Statement file is small and self-contained]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Statement file#Safe is not vacuous for a stuck image]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#A returning function can be Safe]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#push2 holds under its contract for every trace]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#A panicking answer breaks FnHolds]]`
- [x] 6.8a Exec facts: `-- @tg: verifies:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate#Unmatched break is a fault, not a missing derivation]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate#Determinism is axiom-clean]]` — moved to r1b-llbc-metatheory (owner, 2026-12-17)
- [x] 6.9 Totality tests: `-- @tg: verifies:: [[openspec:rs-semantics#Totality of expression judgments#Totality theorems exist and are axiom-clean]]`, `-- @tg: verifies:: [[openspec:rs-semantics#Totality of expression judgments#Missing fault rule breaks totality]]` (fixture signature) — moved to r1b-llbc-metatheory (owner, 2026-12-17)
- [x] 6.10 Interpreter tests (`#guard_msgs`): `-- @tg: verifies:: [[openspec:rs-conformance#Interpreter over the signature#Run a loop over a slice]]`, `-- @tg: verifies:: [[openspec:rs-conformance#Interpreter over the signature#Fuel runs out]]`
- [x] 6.11 Certified-run tests: `-- @tg: verifies:: [[openspec:rs-conformance#Certified runs#Certified panic of get]]`, `-- @tg: verifies:: [[openspec:rs-conformance#Certified runs#Certified return of a match on an enum]]`
- [x] 6.12 Conformance tests: `# @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#All three S5 functions agree]]`, `# @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#Reference wins on a disagreement]]` (a mutated fixture signature), `# @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#Nothing found is not adequacy]]`
- [x] 6.13 `rust/tests/Axioms.lean`: `#print axioms` under `#guard_msgs` for every certified run, `Safe`/`FnHolds` theorem (both polarities), `exec_deterministic`, `exec?_sound`, `exec?_loopfree_total` and totality theorem added here

## 7. Docs and graph

- [x] 7.1 `rust/docs/semantics.md`: the value model, loans, faults, the trace, and how to read the export; error anchors used by `#lh_rs_run`
- [x] 7.2 Add a `tg.md/rust-semantics.md` section explaining `rs-semantics` and `rs-conformance` (typed `Concept` where it defines terms), with `openspec: [rs-semantics, rs-conformance]` in its frontmatter
- [x] 7.3 Update `changes#R1 — LLBC semantics` in `tg.md/changes.md`: status `applied`, and `cites::` edges for the decisions realized, including the new D-R1.x decisions
- [x] 7.4 Record the measurements in `bench/results/R1.json` (export size, elaboration time, certificate sizes and check times, interpreter speed, conformance counts)

## 8. Validation

- [x] 8.1 `lake build` and `lake test` in `rust/`; `lake env lean` on each new file alone, each in seconds
- [x] 8.2 `cargo fmt --check`, `cargo clippy -- -D warnings`, `cargo test` and `cargo miri test` for `rust/examples/s5`
- [x] 8.3 `python3 -I scripts/check-rs-mirror.py` and `python3 -I rust/tests/conformance/run.py --seed 0`
- [x] 8.4 `openspec validate r1-llbc-semantics --strict`, `tg check`, `tg ontology check`, `tg trace rs-semantics --gaps`, `tg trace rs-conformance --gaps`; close every gap
- [x] 8.5 `CHANGELOG.md` entry: the signature, the export, the statement file, conformance counts, and the axiom audit output

Progress note (1.1, 1.2, 2026-12-17): S6 confirmed the LF route (decisions#LLBC semantics as an
environment-style LF signature), so the design stands. The constructor table was checked against
Charon `a6031c2`. `Assert` and `Call` gained the fields `call`, `safety` and `on_unwind`, and the
out-of-scope list now names the non-scalar casts, the assert kinds and the abort kinds left out.
1.3 records decisions and amends two accepted sections: it waits for human review, as the task says.

Progress note (5.1): `rust/examples/s5` holds the eleven functions, with `lh.toml` listing each
with its argument types and constants (a format defined here). `cargo test` and
`cargo +nightly-2026-11-25 miri test` pass, including the expected panics.

1.3 (2026-12-17): D-R1.1, D-R1.3, D-R1.4 and D-R1.5 recorded as written. D-R1.2 recorded as amended
(fixed-width bits, owner's decision), and D-R1.6 recorded as a constraint. The amendment of
*Rust semantics as an LF signature on LLBC* is recorded, and the constraint already named
`Statement.lean`. A finding is recorded too, *LF premises are written in search order*:
lean-elpi's `#mode` reads `<-` premises in reverse of the search, so 2.8's `#mode` lines wait for an
upstream fix. Review of the trusted files happens before archive, as the owner decided.

Completion (2026-12-18):
- **Conformance.** Seed 0 gives 214 inputs each for `sum_slice`, `get_or_zero`, `incr` and `div`, all agreeing natively, under Miri (nightly-2026-11-25) and in the semantics (`bench/results/R1-conformance.json`).
  - The first full run flagged the ` (rule …)` suffix of the semantics' report as a disagreement. The runner now strips it, and its per-function cache reuses that run's 642 semantics outcomes. The signature had changed only in comments in between.
  - The full run takes hours, because a run costs 1–30 s. CI runs the short `test_conformance.py`.
- **Owner's review.** The owner approved the trusted base (signature, export, `Statement.lean`) as committed at ddb513c, on 2026-12-17.
