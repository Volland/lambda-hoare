# Changelog

All notable changes to λHoare. Each entry names the OpenSpec change it applies.

## P1 — Paper results (`p1-paper`), 2026-12-24

- P1 has its results (`paper/p1/`, no pending value). λHoare proves 19 of the 61 correct Textbook programs from given invariants and refutes all 23 incorrect ones, about the programs under LHL's semantics.
- H1 and H3 are contradicted, H2 is partly supported, H4 was not tested (licence). The paper lists every deviation from its plan.
- Corrected: the plan said no proof-layer result existed when it was fixed. The repository shows M2 and M3 results from earlier that day.
- New `bench/p1_measure.py` and `bench/results/P1.json`. Known defect: `lh_export` rejects `chain n`.

## P2 — Paper draft (`p2-paper`), 2026-12-23

- First draft of paper P2, *Safe Rust as an LF Signature* (`paper/p2/`, 12 pages). Every measured number is read from `bench/results/` or counted from the sources; the build fails on an undefined reference.
- It reports 8 of 14 public functions of `adler32` and `adler2` proved, and that neither checksum loop is. Theorems are about the translated programs under our semantics, conformance-tested against rustc and Miri.
- Not published. The owner's review and the human review of the `std` contracts are open.
- Found on the way: P1's build prints no bold or italic text on macOS, because XeTeX cannot use the variable STIX Two Text. Both papers now use STIXGeneral.

## `main` and `site` joined, 2026-12-23

- The two lines implemented M1 to R2 and R1b separately. The merge keeps the code, proofs, results, specs and `tg.md/` of `site`, which has the later milestones, and the website, its Pages workflow and the README of `main`.
- Not carried over from `main`: its own copies of the archived changes and of tests that `site` has under other names. All 23 Textbook refutations are in `tests/RefuteTextbook/Part1.lean` to `Part4.lean`.
- README and website now state the status through M6c and R4, with what is not done.

## R1d — Values behind shared call arguments (`r1d-shared-call-args`), 2026-12-23

- **Trusted semantics changed, approved by the owner**: an opaque call's event now shows the value behind a top-level `&` argument (`argview`, `cargs`, `opqv` in `rust/elpi/lh_rs_sig.elpi`, exported to `Llbc.lean`). A `&` that cannot be read is a fault. `Statement.lean` did not change.
- **Six contracts on `&`**: `Vec::len`, `Vec::is_empty`, `Option::is_some`, `is_none`, `Result::is_ok`, `is_err`; 25 in all. **No person has reviewed them yet** (`rust/docs/std.md`). All six are used in proofs (`rust/tests/StdLib/Shared.lean`).
- **Conformance rerun**, natively and under Miri, seed 0: 21,404 events of the real `std`, 21,077 inside `pre`, no failure; 1712 of 1712 inputs agree on the translated images, and 921 case-study inputs without a disagreement. This is evidence on those inputs, not a proof.
- **Still without a contract**: functions that return a borrow (slice iterators, range indexing, `Deref::deref`). **The main loop of `adler32` stays unverified.**
- **Audit**: 16 new entries in `rust/tests/Axioms.lean`, none beyond `propext`, `Classical.choice`, `Quot.sound`.
- The theorems are about the translated programs under our semantics, conformance-tested against rustc and Miri, not about rustc's output.

## R4 — std contracts and case studies (`r4-std-contracts`), 2026-12-23

- **Contract library** (`rust/LambdaHoareRust/Std/`): 19 assumed contracts for `Vec`, `Option`, `Result`, integer operations and `cmp`, each with `_sat`, `check` and `check_iff`. They are hypotheses of the theorems that use them, never axioms. **Reviewed by the agent only; the human review is still open** (`rust/docs/std.md`). `Vec` contracts that allocate cover integer elements.
- **Two wrong contracts found in that review and fixed**: `Vec::with_capacity` promised no panic at any capacity, and `Vec::push` bounded elements instead of bytes. The recorded events had missed both; a panicking capacity is now recorded and kept as a regression.
- **No contract for functions that take `&`** (`len`, `is_some`, slice iterators, range indexing): the semantics shows an opaque call a loan, not the value behind it. This waits for its own change.
- **Commands**: `std_ext% f.opaques` builds `ext` through `rust/elpi/lh_rs_std.elpi` and refuses a contract without `_sat`; `#lh_rs_assumptions` lists what a theorem assumes; `#lh_rs_check_events` decides recorded events. A missing contract is reported with path, caller and span.
- **Conformance against the real `std`**: 20,203 events, 19,876 of them inside `pre`, natively and under Miri, no failure (seed 0). Tested, not proved complete.
- **Case studies**, vendored unchanged: `adler32` 1.2.0, 5 of 8 public functions proved; `adler2` 2.0.1, 3 of 6. **Neither crate's main checksum loop is verified**; each `REPORT.md` gives the reason for every function not done. The images agree with the crates on 921 seeded inputs, natively and under Miri.
- **Assumed by the case studies**: `LambdaHoare.Rust.Std.u32_from_u8` (`update`, `remove`, `do1`) and `LambdaHoare.Rust.Std.u32_from_u16` (`checksum`); the other theorems assume nothing.
- **A bug in the published `adler32`**: `remove` gives a wrong hash for a `size` well above 65521, confirmed by running the crate. Reported upstream on 2026-12-23: https://github.com/remram44/adler32-rs/issues/24.
- **Translator**: a `const` whose initializer is one integer literal becomes that literal (owner's decision); images list their opaque calls.
- **Tactic**: evaluates contracts at symbolic arguments; `push2` is proved for a vector of symbolic contents and length. `sum_slice` now takes 30 s (587 s in R3) and `max_index` 114 s (2802 s).
- **Audit**: 101 new entries in `rust/tests/Axioms.lean`, none beyond `propext`, `Classical.choice`, `Quot.sound`; `rust/tests/NoAxioms.lean` walks the environment and finds no `axiom` in the sub-package.
- The theorems are about the translated programs under our semantics, conformance-tested against rustc and Miri, not about rustc's output.

## R1c — LLBC totality (`r1c-llbc-totality`), 2026-12-23

- **`exec?_loopfree_total`** (`rust/LambdaHoareRust/Totality.lean`): on a well-formed statement without loops and calls and a well-formed state, `exec?` returns an outcome for every fuel above `fuelBound` of the statement's depth and the state's size.
- **Expression judgments**: `eval_operand_total`, `eval_rvalue_total`, `read_place_total`, `write_place_total`, over well-formed inputs. All proved by hand: lean-elpi's `#total` rejects the four families because it reads premises in the order written, and reordering them would change the trusted export.
- **Shared fuel**: the helpers of `exec?` use its fuel instead of a constant 100000.
- **Spec amended** (owner's decision): the first wording had no well-formedness condition and is false. `strayLender_none` proves it: with a value lent to nobody, a drop has no outcome at any fuel.
- **Missing-rule test**: deleting `binop_div_zero` from copies of the signature and the export breaks the proof of `eval_rvalue_total` (`scripts/test-check-rs-mirror.py --export`, run in CI).
- **Audit**: `rust/tests/Axioms.lean` pins the axioms of all 181 theorems of this change and of `drop_total` (none beyond `propext`, `Classical.choice`, `Quot.sound`).
- Not covered: loops, calls, and that well-formedness holds at the start of a translated program or is kept by loops and calls.

## R3 — Rust proof rules (`r3-rust-proof-rules`), 2026-12-23

- **Ported** from the first R3 run's work in progress (`06f98c8`..`7e49f77` on main), by the owner's decision of 2026-12-21, which also sets the route and the trust-base extension below.
- **WP over LLBC** (`Proof/Wp.lean`): one rule per statement form, premises over the exported relations; `Wp.sound` and `fnProvable_holds` prove it against `Exec` (`[propext]`).
- **`lh_rs_wp`**: ELPI (`rust/elpi/lh_rs_proof.elpi`) plans the rules, Lean runs the plan; `rs_inv` inverts premises symbolically and `rs_arith` closes bit arithmetic from forward facts. Proved: `incr`, `get_or_zero`, `mid`, `get`, `sum_slice`, `max_index`.
- **Typed preconditions** (owner's decision): `Statement.lean` gains `Ty`, `ArgTy`, `Val.HasTy`, `ArgsTy`, `Bits.len`, `Ity.width` and `Val.sumNat` (213 lines, cap raised to 220), and every generated `pre` begins with `ArgsTy`.
- **Amended**: D-R3.2 (relations, not functional evaluators) and D-R3.4 (ELPI plans, Lean builds the term), with the `rs-proof` requirements that follow them; R1c's fuel bound (depth and state size).
- **Slice bound** (owner's decision): `Val.HasTy` gives a slice fewer than `2^63` elements (Rust's `isize::MAX`); `get` is proved by `lh_rs_wp`, with `rs_nth` rewriting element reads in a postcondition.
- **Loops**: `Wp.loop` in `lh_rs_wp cert := c`, with the invariants of `rust/certs/` (`RsInv` sees the arguments). A dry run of the body frames the invariant: at the loop's head the state is the entry state with the slots the body writes replaced by fresh variables. `sum_slice` is proved (`rust/tests/Proof/Loops/SumSlice.lean`, about 10 minutes) with one invariant: `i ≤ len`, `s = es.sumTo i`, `s ≤ 999 * i`. New in the tactic:
  - `rs_inst` applies a hypothesis about every element of a list at the elements the run read;
  - the view helpers' lemmas (`Val.sumTo_step`, `Val.sumTo_step0`, `Val.sumNat_of_sumTo`) close a partial sum's step and the post;
  - a fault outcome is refuted by arithmetic before anything else is tried.
- **Proof terms**: each statement's continuation is proved on a fresh goal and becomes an auxiliary theorem once all goals close (84 for `sum_slice`), and the inner steps record no info trees: Lean instantiated nested delayed assignments, and every recorded goal, in time quadratic in the run's length. `lh_rs_wp` runs without error recovery, so a step that fails (a nested `by` included) is never kept with `sorry`, and a leaf of an invariant that no closer proves is reported as a goal instead of dropped.
- **`max_index`** is proved (`rust/tests/Proof/Loops/MaxIndex.lean`, about 18 minutes with its certificate alone; 47 minutes in the full test run, where a weak candidate fails first and other builds share the machine; axioms `[propext, Classical.choice, Quot.sound]`) with one invariant: `m < i ≤ len` and `Val.IsMaxTo es i m`, `xs[m]` a largest of the first `i` elements. New for it:
  - signed comparisons: `Flipmsb.spec` and `Cmpi.s_spec` (`Proof/Div.lean`) order `Cmpi .sg_s` by `Bits.toInt`, and `rs_arith` uses them (`[propext, Quot.sound]`);
  - `Val.eltI` and `Val.IsMaxTo` with their entry, keep and replace steps, and the post lemmas `Val.isMaxTo_forall_i32` and `Val.isMaxTo_zero_i32`;
  - `rs_post` proves a conjunction one conjunct at a time, and `rs_arith` rewrites `decide p = true` to `p` before its literal simprocs.
- **Audit**: `rust/tests/Axioms.lean` pins the axioms of the forward lemmas `rs_arith` adds and of the view helpers' lemmas (29 entries, none beyond `propext`, `Classical.choice`, `Quot.sound`); `rust/tests/Proof/Facts.lean` checks that an `Iadd` on a free payload is closed from `iadd_u_ok` with `Iadd` kept whole, a signed comparison's order, and the certificate types.
- **Opaque calls**: `lh_rs_wp` uses a callee's contract through `TraceOk` (`callG_holds`, `[propext, Quot.sound]`, `rust/tests/Proof/Errors.lean`). It refuses to plan when `ext` has no contract for the callee, and leaves the panic open when a contract admits one. `push2`, whose `&mut Vec` has symbolic contents, is still proved by `inv_tac` only.
- **Certificate search**: `lh_rs_wp candidates := c (depth := n) (time := s)` tries the candidates in order, stops each at the first goal it cannot close, and reports where each failed. `max_index_holds` is proved this way: `max_index.weak` fails at the bounds check, `max_index.cert` succeeds.
- **Failure reports**: every goal left names the `Wp` rule or certificate entry it comes from, with an anchor in `rust/docs/proof.md`. `incr` without its precondition fails at `Wp.assert` with `fk_overflow`.
- **Proof mirror**: `scripts/check-rs-mirror.py --proof` checks 20 statement forms against 18 `Wp`/`WpCases` rules and the planner's 18 clauses.
- **No intermediate assertion** is written by hand: unification infers 161 for the six functions, and their certificates hold 2 invariants (`rust/tests/Proof/Report.lean`).
- **Docs**: `rust/docs/proof.md`, `tg.md/architecture/rust-proof.md`, four decisions. Decisions taken while applying are in the change's `notes.md`.
- **Measurements**: `bench/results/R3.json`. The axioms of the six theorems are `[propext, Quot.sound]` for `incr` and `get_or_zero` and all three allowed ones for `mid`, `get`, `sum_slice` and `max_index`.
- Not refuted ≠ correct: each `*_holds` theorem is about the program under our semantics, which is conformance-tested against rustc and Miri, not about rustc's output.

## R1b — LLBC metatheory (`r1b-llbc-metatheory`), 2026-12-21

- **Determinism**: `Llbc.exec_deterministic` (no axioms). `scripts/gen-exec-facts.py` runs a groundness mode analysis of the signature (224 judgments moded, 203 with outputs) and generates `rust/LambdaHoareRust/Det.lean`: one uniqueness theorem per judgment reachable from `exec`. They are proved per mutual block by the export's recursors (`det_rec`) and an inversion tactic (`det_tac`, `DetTac.lean`), in about 8 s.
- **Interpreter**: the same script generates `ExecFn.lean`, a proof-carrying interpreter with one function per judgment. `exec? fuel F s st` drops the derivation, and `exec?_sound` follows. `exec? 10` on a call of `f() { loop { break 3 } }` gives `some (o_fault f_stuck)`.
- **Statement theorems** (`rust/tests/Semantics.lean`):
  - `get_in_safe`: `Safe` for `get` on `[1, 2]` with `i = 1`.
  - `push2_holds`: `FnHolds` for `push2` under the test contract of `vec_push`, for every trace and every `Vec<u32>`, proved by `inv_tac` over a symbolic vector.
  - Both depend on `propext` only.
- **Finding**: with any `Val` as element, `push2` can end in `co_fault f_stuck` (vector `[v_mloan 0]`). `push2Spec` now admits `u32` elements only, by the owner's decision.
- **Split**: totality of `exec?` on loop-free code, totality of the expression judgments and the missing-fault-rule mutation test move to a new change, R1c.
- Not refuted ≠ correct: these theorems are about programs under our semantics, which is conformance-tested against rustc and Miri.
- Ported from the first R1b run (`b800121`, `a90582f` on main) by the owner's decision of 2026-12-20, which adopts the split of totality into `r1c-llbc-totality` (proposed here), the generated proof-carrying `exec?` and push2's `Vec<u32>` precondition. Every check was rerun here.

## R2 — Translator and contracts (`r2-rust-translator`), 2026-12-21

- **`cargo lh`** (`rust/crates/cargo-lh`, stable Rust, `#![forbid(unsafe_code)]`) has three commands:
  - `extract` runs the pinned Charon (0.1.343, a6031c2) and refuses another version with exit code 2;
  - `translate` writes `rust/out/<crate>/{Image,Spec}/<f>.lean`, `Names.lean`, `images.json`, `specs.md` and the spec-conformance files, then elaborates each with `lake env lean`;
  - `check` reports without writing.
  `--message-format json` gives one diagnostic per line (`stage`, `fn`, `span`, `charon_ctor` or `rule`, `message`, `doc`). Usage and the refused constructs are in `rust/docs/translator.md`.
- **Translator** (`rust/elpi/lh_rs_translate.elpi`, about 620 lines, untrusted): one clause per Charon constructor, translated or refused. Charon's JSON reaches it as generic `j.*` terms, with `u128` values exact. It runs in the compiled `lh-rs` executable (0.2 s for the s5 crate).
  - `scripts/check-rs-translator.py` checks all 102 constructors against the pin.
  - The fixtures' inline assembly, still-generic item, macro-generated spec and bad specs are refused with their spans.
  - `StatementKind::Borrowck` (`FakeRead`) is a no-op (`exec_nop`).
- **Contracts**: `lh-spec` adds `requires_lean`/`ensures_lean` and now keeps the item's spans. `rust/elpi/lh_rs_spec.elpi` turns `requires`/`ensures` (with `old`, `result`, `forall`, `exists`, `==>`) into `f.spec : Spec`, as a `match` that `decide` evaluates. Rust's `/` and `%` become `Int.tdiv`/`Int.tmod`, since Lean's `Int` division is Euclidean. `rust/docs/contracts.md` describes the language.
- **Statement file** (trusted, for the owner's review): the numeric views `Num.toNat`, `Bits.toNat`, `Bits.toInt`, `Val.len` and `Val.nth` bring it to 139 lines (cap 150). `#guard`s check them on `i32`/`u32` boundaries.
- **Proofs**: `rust/tests/Translate/Specs.lean` proves what the generated `get`, `incr` and `get_or_zero` contracts mean (`[propext]`, `[propext, Quot.sound]`). Golden tests of the clauses are in `rust/tests/Translate/Clauses.lean`.
- **Conformance** (`run.py` now runs the translated images through the compiled `lh-rs batch`), seed 0, eight functions of `rust/examples/s5` (`incr`, `get`, `sum_slice`, `get_or_zero`, `div`, `max_index`, `big`, `mid`):
  - 1712 of 1712 inputs agree under rustc with overflow checks, Miri and the semantics;
  - 1765 of 1765 checks of quantifier-free spec clauses agree between the Rust evaluators and `decide` in Lean;
  - mutation tests catch a translator mapping checked subtraction to addition, and a spec translator mapping `<=` to `<`.
  This is not a proof of adequacy: a theorem about an image is about the program under our semantics and this translation.
- **Finding**: with overflow checks on, Charon emits `hi - lo` as a `sub_with_overflow` call, not `BinOp::Sub`. The translator mutation scenario now names that clause.
- Ported from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20, which adopts the extension of the trusted `Statement.lean` (numeric views, cap 150 lines) and R2's decisions. Three scenarios carry main's wording corrections: `get.spec.pre` is a `match` proved equivalent to the stated form, the output directory is `s5_conformance`, and the mutation scenario names `sub_with_overflow`, which Charon 0.1.343 emits for checked subtraction. Checks rerun here with the pinned Charon 0.1.343 (a6031c2).

## R1 — LLBC semantics (`r1-llbc-semantics`), 2026-12-20

- **Signature** (`rust/elpi/lh_rs_sig.elpi`, trusted, reviewed by the owner): safe LLBC as an LF signature, about 1,700 lines and 280 families. It covers:
  - fixed-width little-endian bit arithmetic with overflow, division and shift panics;
  - Aeneas-style loans and borrows in place;
  - `f_stuck` rules for every state the rules do not accept;
  - opaque calls answered by an argument-carrying trace (`o_env` when unanswered);
  - eight structural builtins.
- **Export** (`scripts/export-llbc.py` writes `rust/LambdaHoareRust/Llbc.lean`): 1,378 lines that elaborate in 2.5 s. The export's 218-judgment mutual block is split into strongly connected components (`scripts/split_mutual.py`); unsplit, it did not elaborate in 10 minutes.
- **Statement file** (`Statement.lean`, 109 lines, trusted): `Contract`, `TraceOk`, `Safe`, `Arg`, `entryState`, `mutFinals`, `Spec`, `FnHolds`.
- **Interpreter and certificates**:
  - `#lh_rs_run` runs an image by ELPI search and names the rule behind a fault.
  - `scripts/gen-rs-images.py` writes 26 hand-built images and their tests.
  - Ten `lf_certify` runs do not depend on any axioms.
  - `moved_not_safe` and `push2_not_holds_without_contract` prove the statements are not vacuous; the latter uses `[propext, Quot.sound]`.
- **Mirror check** (`scripts/check-rs-mirror.py`): 102 constructors of Charon 0.1.343 (a6031c2), 71 covered by named clauses and 31 outside R1 with reasons.
- **Conformance** (`rust/tests/conformance/run.py`, seed 0): 214 inputs each for `sum_slice`, `get_or_zero`, `incr` and `div`, all agreeing under rustc with overflow checks, Miri and the semantics. This is not a proof of adequacy: theorems are about programs under this semantics.
- **Split** (owner's decision): determinism, `exec?`, totality, `Safe` for `get` and `push2_holds` move to `r1b-llbc-metatheory`.
- Ported from the first R1 run (`df6075c`..`bf84584` on main, without the M6b/M6c commits between them) by the owner's decision of 2026-12-20, which adopts the trusted signature and statement file as reviewed there, the integer rewording and the R1b split. Every check was rerun here, the conformance included (rustc with overflow checks, and Miri on nightly-2026-11-25).

## M6c — Measured interleaving search (`m6c-conc-search`), 2026-12-20

- **Baseline** (`bench/results/M6c.json`): along the gcNoShade witness, the liveness canonicalisation took 70 ms of the visited key's time per configuration. It now computes each `while tt` loop's live-in set once at setup, which brings it to 21 ms (`elpi/lh_conc_search.elpi`).
- From the known entry state, the search still expands about one configuration per 1.4 s and does not reach the witness in 900 s.
- **Scope amended** (owner's decision): unaided discovery of the GC mutants is deferred. Both stay refuted from given witnesses, which the kernel checks like found ones.
- **Tests**: `tests/ConcRefute.lean` gives the same results with the memo, and `bench/tests/test_m6c.py` checks the baseline.
- Ported from the first M6c run (`75354de`, `caba1e0` on main) by the owner's decision of 2026-12-20, which confirms the amended scope. `bench/results/M6c.json` is the first run's measurement (2026-12-17); the memo's effect on results is checked again here by `tests/ConcRefute.lean`.

## M6b — Rely-guarantee proofs (`m6b-conc-rg`), 2026-12-20

- **Certificates** (`LambdaHoare/Conc/Cert.lean`): `RGCert` holds the ghost type, table, rely, guarantee, precondition and entry ghost, then per-node annotations in pre-order:
  - thread specs per `par`, loop invariants, branch preconditions, `seq` cuts, ghost moves;
  - hint lemmas and `uses` (a lemma for a node's whole triple).
- **`lh_rg`** (`LambdaHoare/Conc/RG.lean`, `elpi/lh_conc_rg.elpi`): ELPI writes a script that applies the `Triple.*` rules backwards, one clause per rule, `call`/`lcall`/`ret`/`retv` included. Lean runs it and the kernel checks the term.
  - A `seq`'s middle assertion comes from a cut, the next loop's invariant, a used lemma, or the weakest precondition of a following assignment, fixed by unification.
  - Compound atomic bodies get `AtomicPost.of_wp` from a `WpD` derivation built by `lh_rg_wpd`.
  - A goal the closer leaves stops the proof at its node, naming the rule, the node and the certificate field.
- **Proved**: `parallelQuickSort_rg`, `gcCoarse_rg`, LHL's `Disjoint`, and `Locked` with four cuts. `#print axioms` for each: `[propext, Classical.choice, Quot.sound]`.
- **Graded** (`lh_rg_export`, `bench/run_lhl_tasks.py conc`, `bench/results/M6b.json`): both benches pass all eight checks of LHL's grader in conc-rg.

  | Bench | Certificate lines | Reference lines | Script lines |
  |---|---|---|---|
  | parallelQuickSort | 873 | 859 | 29 |
  | gcCoarse | 2057 | 2043 | 35 |

  The certificates take their lemma libraries from Meta's reference proofs, and `lh_rg` writes only the top of each proof.
- **Amended scenario**: *Lock with a ghost* now allows the two lock-holding cuts per thread that LHL's `thread_rg` writes, by the owner's decision. Without them, the inferred assertions are not stable.

A proof is a theorem about the program under LHL's semantics, not about any compiled code.
- Ported from the first M6b run (`e6161e9`, `34ae554`, `10fec07`, `1c71166` on main) by the owner's decision of 2026-12-20, which also confirms the amended scenario *Lock with a ghost* (decision *Locked proved with lock-holding cuts*). `lh_rg` loads `elpi/lh_conc_dom.elpi` and `LambdaHoare.Conc.Common.searchSteps`, as M6 does. `list-lhl-names.py` imports `LHLConc.RG` and names the `Triple.*` headers under `LHL.Conc.RG` (627/627). `bench/results/M6b.json` was regraded here: both benches pass all eight checks, as on main; `region_lines` is 29 higher for each (971 and 2159), since the exported region now holds the atomic-body lemmas.

## M6 — Concurrency (`m6-concurrency`), 2026-12-20

The concurrent programs here are LHLConc's. LHL's `concurrency/LHLConc/Syntax.lean` and `Semantics.lean` are trusted beside `Core.lean` for `LHL.Conc.*` statements, by the owner's decision.

- **Step mirror** (`elpi/lh_conc.elpi`): one clause per `LHL.Conc.CStep` constructor, 44 of 44 (`scripts/check-mirror.py --conc`). `atomic` and `await` bodies run through M1's `lh.bigstep`. `#lh_conc_run` (`LambdaHoare/Conc/Run.lean`) prints one execution step by step, following a schedule of thread paths.
- **Differential against the sequential reference** (`tests/ConcDifferential.lean`): `Cmd.toC` of LHL's examples agrees with `LHL.Interp.run` (33/33), and so do the M1 random programs (195/195). Runs the reference does not finish are skipped and counted.
  - One disagreement was found and fixed: `a[n] := 0` faulted `readOutOfBounds` where the reference gives `writeOutOfBounds`. A regression test was added.
- **Search** (`elpi/lh_conc_search.elpi`): depth-first over interleavings.
  - Local steps are taken at once, and only shared steps may switch threads.
  - Preemption bounds are tried from 0 up to 3.
  - A thread without `assert` runs `segment` shared steps (default 1) for free; running on costs a preemption.
  - Threads that hold an `assert` are tried first.
  - A visited map is keyed on live locals.
  - Lean enumerates entry states smallest first, and decides `pre` before any search. Each search stops at the deadline.
- **Refutation** (`lh_conc_refute`, `LambdaHoare/Conc/Refute.lean`) closes `¬ LHL.Conc.CHolds` with `not_cholds_of_fault_mkCEntry` or `not_cholds_of_post_mkCEntry` on an explicit `Reach` chain the kernel checks.
  - A step that runs an atomic body goes through `reach_of_step` (`LambdaHoare/Conc/Witness.lean`).
  - `lh_conc_refute from (…)` replays a given execution. It refuses one whose entry state fails `pre` or that ends inside `post`.
- **Refuted** (`bench/results/M6.json`):

  | Theorem | Program | How | Steps | Search + check |
  |---|---|---|---|---|
  | `racy` | RacyCounter | search | 10 | 0.0 s + 0.0 s |
  | `pqsOverlap_not_ok` | quicksort, right thread sorts `[0, n - 1]` | search | 241 | 10.5 s + 0.3 s |
  | `gcNoShade_not_ok` | GC, mutator never shades | witness given | 141 | 0.1 s + 2.3 s |
  | `gcSW_not_ok` | GC, Stenning and Woodger's split | witness given | 349 | 1.1 s + 1.4 s |

  Axiom audit: `[propext, Quot.sound]`, and also `Classical.choice` for `pqsOverlap_not_ok`.
- **Not refuted, within bounds.** `parallelQuickSort`: 58 entry states, 10,891 configurations, 8.5 s. `gcCoarse`: timeout at 30 s, preemption bound 3. "Not refuted within these bounds" never means correct.
- **Amendments** (owner's decisions, 2026-12-17):
  - The rely-guarantee half moved unchanged to `m6b-conc-rg`.
  - The drafted quicksort mutant (right thread sorts `[p, n - 1]`) is not buggy. It was replaced by `[0, n - 1]`.
  - The search does not reach the GC witnesses within its bounds: about 19 ms per configuration, and `gcNoShade`'s witness needs an entry state of size 7. Both GC mutants are therefore refuted from given witnesses. The unaided scenarios moved unchanged to `m6c-conc-search`.
- Docs: `docs/lh/conc-opsem.md`, `tg.md/architecture/concurrency.md`, and decisions *Preemption-bounded interleaving search*, *Concurrency witnesses replayed as Reach derivations* and *M6 split and scenarios amended*.
- Ported from the first M6 run (`69ff234` on main, with `elpi/lh_conc.elpi` and `check-mirror.py --conc` from its M5 commit) onto this line, by the owner's decision of 2026-12-20, which adopts the split into M6, M6b and M6c. This line's M2 search differs, so the concurrency programs load `elpi/lh_conc_dom.elpi` (the entry-state domain predicates of the first M2 run's `lh_search.elpi`, 228 lines) instead of `elpi/lh_search.elpi`, and the Lean helpers they shared with that `lh_refute` are in `LambdaHoare/Conc/Common.lean`. `list-lhl-names.py` now imports `LHLConc.Refute` and names `Semantics.lean`/`Syntax.lean` headers under `LHL.Conc` (591/591); the drift test of `test-check-mirror.py` copies `concurrency/` too. `bench/results/M6.json` is the first run's measurement (2026-12-17); the theorems it times are rebuilt and checked here.

## M5 — Benchmarks (`m5-benchmarks`), 2026-12-20

- `lh_export` (`LambdaHoare/Export.lean`) wraps `lh_wp`, `lh_hoare` or `lh_vcgen`. It records the script the tactic ran and prints it as an LHL task region. The region writes out every intermediate assertion (`LHL.Hoare.seq_bw (R := …)`), inlines definitions outside the template's import closure as `def lhx_k`, and turns a `using` tactic into a region macro. It refuses constants outside the arm's closure and forbidden constants, naming the rule that introduced them. The region is re-elaborated under the template's header in a fresh `lean` process, and its axioms are checked. Errors point to `docs/lh/export.md`.
  - The recorded script is keyed per `lh_export` run, because Lean elaborates theorem bodies in parallel.
- Grading goes through LHL's own grader (`bench/grader.py`, natively, with the comparator in `.lake/comparator`). Attempts are recorded in LHL's `lhl-attempt/1` schema. `bench/run_lhl_tasks.py` has `export`, `nollm`, `llm` and `summary`, plus single-region grading, with a per-task cache stamped by the pin, the certificate, the driver and λHoare's sources.
- Certificates for the positive Textbook benches (`certs/textbook/`):
  - 53 extracted from Meta's VCGen references by `bench/extract_certs.py`, with 13 cuts dropped.
  - 5 written by hand from the WP references.
  - 3 benches have none (`mergeSortBU`, `quickSortIter`, `quickSortRec`, in `INDEX.json`).
- **No-LLM evaluation** (`bench/results/M5-nollm.json`, `M5-nollm/attempts.jsonl`), with the committed certificate and the default automation on all 61 positive Textbook tasks. Solved means LHL's grader returned `pass`:

  | Arm | Solved |
  |---|---|
  | `hoare` | 19/61 |
  | `vcgen` | 19/61 |
  | `lh` | 19/61 (graded in the hoare arm) |
  | `wp` | 5/61 |

  Unsolved says nothing about the program.
- **Unification measure** (`bench/results/M5-unif.json`): 43 `seq_bw` nodes, and all 43 `R` were found by unification (0 from candidates). This covers 19 proofs plus the `factorial` probe (`bench/unif_probes.json`: the same certificate plus a residual tactic, never counted as solved).
- **LLM evaluation: built, gated, not run.**
  - The decision *LHL's license limits P1 to the no-LLM evaluation* closes the gate. `run_lhl_tasks.py llm` exits 2.
  - The harness is in `bench/agent/`: a headless Claude Code adapter with tools limited to the task folder and `./check`, a 25-check budget, token mapping from the CLI's `usage`, and a throttled queue with rate-limit pause. It is tested against a fake `claude`.
  - The README's *Benchmarks* section states the scope: 61 tasks, four arms, one sample, one Sonnet model, and a harness that replaces `lhlrun`, so pass rates are not comparable with Meta's.
- Tests:
  - `tests/Export.lean`: the arrayMaxB hoare export, a broken region, an inlined helper, a forbidden constant and the arraySum vcgen export. `tests/Axioms.lean` covers the exported theorems.
  - `bench/tests/`: 24 tests covering the gate, driver, agent, no-LLM and commands.
- Decisions: the license decision, the export, the lh arm and grading decisions, and *M5 scenarios amended to the built benchmark* (ten amendments, among them the native grading, the script printing, the unbuilt container, the pilot not run and the factorial probe). Constraint: *Pro plan usage limits*.
- Docs: `docs/lh/README.md`, `docs/lh/export.md`, `tg.md/architecture/benchmarks.md`.
- A solved task is a kernel-checked proof about the program under LHL's semantics (LHL @1cd8c69), accepted by LHL's grader. An unsolved task is not evidence of a bug.
- Ported from the first M5 run (`6cf5848` on main) onto this line, by the owner's decision of 2026-12-20, with its ten task amendments and the license decision (`llm_evaluation: not-permitted`). Left out: M6 material in that commit (`elpi/lh_conc.elpi`, `check-mirror.py --conc`) and its site pages; the README's `## Benchmarks` section is taken. `list-lhl-names.py` skips `LHL.lh_no_such_rule`, the name `lh_export`'s `break-refine` fault injection writes on purpose (514/514). The no-LLM run was redone on this line after `lake build Certs` (the textbook certificates are not a default target): hoare 19/61, vcgen 19/61, lh 19/61, wp 5/61, the same benches as main's run; `M5-unif.json` identical.

## M4 — VCGen and opsem (`m4-vcgen-opsem`), 2026-12-20

- `lh_vcgen` (`LambdaHoare/Vcgen.lean`, `elpi/lh_vcgen.elpi`) proves `LHL.Vcgen.ProgramProvable` by `ProgramProvable.intro A invs [] procs main` from the M3 certificates. ELPI mirrors LHL's `annotAux` (15 equations), `vcj` (16) and `rel` (15) clause by clause, keeping LHL's markers. It computes each body's conditions and a proof skeleton. Lean checks the conditions against `vcj` by definitional equality before building any proof: 2–5 ms per body. A mismatch names the first marker path (`vc mismatch at main/while1/wframe`), and a fault-injection option keeps that path tested. Residual goals are tagged as LHL names them (`main.while1.inductive`) and go through LHL's `vc_gen`, `vc_intros` and `vc_entry`, then `vc_arith | omega | simp_all`, then `using`. Options `lh.discharge`, `trace.lh.bench`; tactics `lh_goal_tags`, `lh_vcgen_close`. Errors follow M3's format and point to `docs/vcgen.md#loops`, `#calls` and `#residual-goals`.
- `lh_opsem` (`LambdaHoare/Opsem.lean`, `elpi/lh_opsem.elpi`, rule library `LambdaHoare/Opsem/Rules.lean`, 555 lines, imports only `LHL.Opsem.Scope`) proves `LHL.Holds` within the opsem scope. M3's WP clauses build a `SafeD` derivation; a table maps each `WpD` rule to its `SafeD` rule. `safe_of` makes it `LHL.Safe` by induction on `BigStep`, inverting each of the 39 constructors once. Calls go through contracts (`procHolds_of_bodies`, by induction on call depth).
- Theorems (all axiom-clean; each passes `#lh_arm_check` for its arm):
  - `arrayMax`, `factProg`, `clampProg` and `searchProg` in VCGen (`tests/Vcgen.lean`). `using` is needed by three programs; `arrayMax` uses LHL's own exit proof.
  - The same four plus `svSafe` in opsem (`tests/Opsem.lean`).
  - The regression `store_oob_unsafe`.
  - `tests/Axioms.lean` checks that the public theorems of `Rules.lean` and `Vcgen.lean` use only `propext`, `Classical.choice` and `Quot.sound`.
- Scripts: `check-mirror.py --vcgen` (`vcj 16/16, rel 15/15, annotAux 15/15`) and `--opsem` (`BigStep 39/39 inverted`), with scenario tests; `list-lhl-names.py` 412/412.
- `bench/run_m4.py` writes `bench/results/M4.json`. 9/9 theorems checked.
  - VCGen: proof-term DAG 7330–14149 nodes against LHL's reference proofs' 7936–10814; kernel 43–140 ms.
  - Opsem: 1839–10439 nodes against LHL's hand proofs' 782–3779.
  - `opsem_rules_lines` 555 (at most 600).
- Decisions accepted:
  - The three D-M4 decisions.
  - Opsem rules built as an inductive `SafeD` with one soundness theorem, instead of one `safe_*` lemma per command.
  - The arm check counts realized lemmas (`congr_simp`, `splitter`, `_simp_<n>`, …) as their definition's when realized in another module.
  - Seven scenarios amended to the layers as built (decision "M4 scenarios amended to the built layers"). Among them, the non-inductive-invariant example now uses a genuinely non-inductive invariant.
- Docs: `docs/vcgen.md`, `docs/opsem.md`, `tg.md/architecture/vcgen-rules.md`, `opsem-rules.md`.
- Ported from the first M4 run (`bb0d81d` on main) onto this line, by the owner's decision of 2026-12-20, with its scenario amendments; the VCGen clauses use M3's renamed `lh.sx.*` accessors. The three M4 entries left in `tg.md/decisions-proposed.md` are removed, as `decisions.md` accepts them.
- Each theorem is about the program under LHL's semantics (LHL @1cd8c69), checked by the kernel.

## M3 — Proof layer: WP and Hoare (`m3-proof-layer`), 2026-12-20

- `lh_wp` and `lh_hoare` (`LambdaHoare/WP.lean`, `LambdaHoare/Hoare.lean`, driver `LambdaHoare/Proof.lean`) prove `LHL.WP.ProgramProvable` and `LHL.Hoare.ProgramProvable`. ELPI builds the derivation, one clause per `WpD` constructor (`elpi/lh_wp.elpi`) and per `HoareP` constructor through LHL's backward rules (`elpi/lh_hoare.elpi`); every intermediate assertion is inferred by unification (second premise first). Lean closes residual goals with a fixed list per method, then the optional `using tac`. Options `trace.lh.proof`, `lh.print_term`, `lh.errors.json`, `lh.maxCandidates`.
- Ported from the first M3 run (`ff21e46` on main) onto this line's M1/M2, by the owner's decision of 2026-12-20. The proof layer's assertion code joins M2's in `elpi/lh_assn.elpi`; its symbolic-state accessors are renamed `lh.sx.*` so they do not clash with the execution layer's `lh.st.*` (`elpi/lh_eval.elpi`), which `lh_proof` now also accumulates. `LambdaHoare/Candidates.lean` carries its own `mkState`/`entryText`; test helpers `#lh_expect_ok`/`#lh_expect_fail` are in `tests/Expect.lean`.
- Certificates are LHL `Annots` values (`certs/`, `LambdaHoare/Cert.lean`, `elpi/lh_cert.elpi`): invariants matched to loops in pre-order and framed as LHL's VCGen frames them, contracts inlined. Cuts, `arity := false`, unused or missing invariants, irreducible constants and missing callee contracts are refused before any proof is built. Candidate lists (`LambdaHoare/Candidates.lean`) are filtered by loop count and by runs of LHL's `evalExpr`/`evalBExpr` on small entry states, then tried in order.
- Theorems (axiom audit: every one depends only on `propext`, `Quot.sound` and, for the loop and call programs, `Classical.choice`; each passes `#lh_arm_check` for its arm): `svSafe`, `arrayMax`, `factProg`, `clampProg`, `searchProg` in both methods (`tests/WP.lean`, `tests/Hoare.lean`), `chain3_wp_ok`, regressions and certificate tests (`tests/Cert.lean`, `tests/Errors.lean`, `tests/ArmCheck.lean`). `searchSpec`/`findSpec` (`tests/Specs.lean`) accepted by the owner.
- Checks: `check-mirror.py --proof` `WpD 17/17, HoareP 15/15`; `list-lhl-names.py` 381/381. `bench/results/M3.json`: 10/10 program theorems checked, intermediate assertions in certificates 0, cuts 0, `using` in 6 of 10. `chain n`, n = 3…7: rule applications 18→34 (linear), residual goals 16→256 (`2^(n+1)`, one per path without cuts), 4 s → 822 s.
- Decisions accepted: D-M3-1…6 and "M3 scenarios amended to the built proof layer" (the ten scenario amendments of the first run); `tg.md/architecture/wp-rules.md`, `hoare-rules.md`, `docs/proof-layer.md`.
- Each theorem is about the program under LHL's semantics (LHL @1cd8c69), checked by the kernel.

## M2 — Refutations (`m2-refutations`), 2026-12-20

- `lh_refute` / `lh_refute?` (`LambdaHoare/Refute.lean`): closes `¬ LHL.Holds S P` with `LHL.Interp.not_holds_of_runRefutes`, an explicit `upd`-chain entry state, `hmain := rfl`, an `IsEntryState` proof with one case per array, and the run replayed by `decide +kernel`. Options `(fuel := N)`, `(timeout := S)`, `(trace := true)`, and `using tac` for tier-3 witnesses; `set_option lh_refute.timing true` logs the search time.
- Search in ELPI (`elpi/lh_search.elpi`, `elpi/lh_assn.elpi`): domain `-3..3` plus harvested program and spec constants ±1 and BitVec boundaries per width; array lengths `0..4`; candidates by total absolute value with level jumps; explicit havoc oracles; fuel 100 → 1,000 → 10,000; precondition filtered in ELPI by reflection, else by a Lean `decide`; a bounded guess (`BDec`) recognises bad exits of undecidable posts during the search only.
- 28 theorems, all axiom-clean (`propext`, `Classical.choice`, `Quot.sound` at most): `svBug` (oracle `[99]`), `divProg`, `noValProg`, `arrayMaxBuggy` (`n = 1`, `a = [-1]`), the 23 Textbook-83 negatives (`tests/RefuteTextbook/*.lean`) and `arrayMaxA` spliced into a copy of LHL's WP task template under the template's own imports. Witness tiers on the 23: tier 0 (fault) 8, tier 1 13, tier 2 1 (`naiveMatchB`), tier 3 1 (`kadaneB`, a short `using` tactic). 19.6 s for all 23 (`bench/results/M2.json`, max 4.7 s for `matElemB`).
- Tests: golden terms and traces (`tests/Refute.lean`, `tests/RefuteDomain.lean`), failure messages incl. a simulated mirror disagreement through a test-only wrong `assert` clause (`tests/RefuteFailures.lean`; the run is also a regression case in `tests/Differential.lean`), a transitive constant audit of every refutation against the arm scope (`tests/RefuteScope.lean`). `scripts/check-results.py` checks `M2.json`; `scripts/list-lhl-names.py` skips the task-template namespace `LHL.Task`.
- SVD-100 measurement (`python3 -I bench/refute_tasks.py --family svd`): 4/20 refuted, all by a fault (`recAfterrec2callsA`, `recAfterrecA`, `recFibo2calls10B`, `recIdI20O20A`). The other 16 are "not refuted", with their failure reports kept: 8 timed out at 10 s, 7 exhausted the domain, and one Lean process ran past 600 s, because a single run is bounded by its fuel and not by the clock. These are measurements, not M2 targets.
- Decisions: "Refutation terms with an explicit entry state", "Postcondition witness by decided negation", "Refutation search details", "Refutation terms elaborated from source, checked in Lean" (ELPI's `lean.elab` logs errors without failing, so terms are checked in Lean; the design's `lean.infer` check and havoc hook are amended); `tg.md/architecture/refutations.md`.
- A refutation is about the program under LHL's semantics (LHL @1cd8c69). A task the search does not refute is "not refuted", never "correct".

## Site, logo and mini book (no OpenSpec change; documentation only), 2026-12-20

- `site/`: static project site for the volland.github.io section: landing page (how it works, Rust sneak peeks marked as a design preview, credits to Meta's LHL, ELPI, Charon/Aeneas, FPC, the author's Leanpub books), `site/book/` (*The Little Book of λHoare*, ten short chapters), German `impressum.html`, `datenschutz.html`, `agb.html` adapted from pavlyshyn.me (Impressum without the EU-Streitschlichtung paragraph; the EU ODR platform closed in July 2025).
- `site/assets/`: vector logo (`logo.svg`, `logo-mark.svg`, `logo-dark.svg`, `favicon.svg`): λ between Hoare-triple braces; brick and green follow the paper's certificate/unification colours.
- Deployment: `.github/workflows/pages.yml` publishes `site/` to GitHub Pages on pushes to `main`, served at `lhoare.lean4knowledge.com` (`site/CNAME`); README links the site and the mini book.
- `lhoare.lean4knowledge.com` is proxied by Cloudflare; the Datenschutzerklärung names Cloudflare as processor (CDN, Network Error Logging, DPF transfer) in a new § 3.
- `site/papers.html`: titles and status of P1 and P2 (in preparation, no abstracts or PDFs before publication) and LHL's report; linked from the navigation.
- Site brought up to M4: status table (M1–M4 results, the SVD-100 "not refuted" count); the agent comparison corrected (LHL's Hoare/WP assertions are already metavariables; the gain is that no agent drives the derivation); `chain n` numbers as measured in M3; Rust peeks use `#[lh_spec::requires]`/`ensures` and the `cfg(lh_verify)` tool-attribute route (decision "Contracts reach Charon as registered tool attributes").
- P1 preprint linked: `site/papers.html` gives the Zenodo record, version DOI 10.5281/zenodo.25303799, concept DOI 10.5281/zenodo.25303798 and BibTeX; landing page and mini-book sources cite it.
- README: status updated to Track A built through M4 (Track B at spikes), P1 preprint DOI in the header, a Papers section with both DOIs and BibTeX.
- README "The idea" reworded to match the P1 preprint: LHL's three logics are sound and relatively complete plus an operational method; in Hoare/WP the assertions are already metavariables and the agent drives the derivation; "only invariants and contracts" is stated as an aim, with closer failures reported by cause.
- System fonts only and no third-party requests, so the Datenschutzerklärung's "no cookies, no external content" holds.## P1 — Paper revision after editor review (`p1-paper`), 2026-12-16

- Draft (20 pages, results pending) published on Zenodo as a preprint: DOI 10.5281/zenodo.25303799. Later versions with results are to be uploaded as new versions of the same record.
- Premise corrected against LHL's report (Fig. 9, §4.4): LHL's Hoare proofs already leave intermediate assertions as metavariables; λHoare's contribution is restated as a proof-producing generator for the Hoare and WP judgments, positioned against proof-producing VCGs and Foundational Proof Certificates.
- "Only invariants and contracts are needed" is now an aim: tasks whose side goals need a lemma (e.g. LHL's factorial) fail by design and are counted by cause.
- `ite`/`whileDo` clauses described through LHL's `ite_bw` and `strengthen`; the 2^n tree-size risk on conditional chains is stated and becomes H3.
- Evaluation: vcgen is the main baseline (with and without cuts); H1–H4 restated so each can fail; paired per-task size test; `chain n` for n = 2…10; §5.5 lists the plan changes. `scripts/results.py` gains the matching keys and prints the plan's digest.
- Figures: Fig. 3 at text width, Fig. 4 redrawn with shape-coded marks, Fig. 5 overlap fixed. Bibliography: 15 new entries, missing page numbers added.
- Proposed decision: "P1 plan revised after the editor review" (`tg.md/decisions-proposed.md`).

## M1 — Execution layer (`m1-execution-layer`), 2026-12-16

- ELPI mirror of LHL: `elpi/lh_ast.elpi` (one declaration per constructor of the syntax and result types, Fault, Exit, states), `elpi/lh_eval.elpi` (`evalExpr`/`evalBExpr`/`evalArgs`, Euclidean division and BitVec operators in clauses), `elpi/lh_bigstep.elpi` (`lh.run` mirroring `LHL.Interp.run`: 39 `BigStep` clauses, 10 propagation arms, fuel, havoc oracle and enumeration with replay), `elpi/lh_show.elpi` (entry state as `mkEntry`, printing), `elpi/lh_reify.elpi` (derivations to `LHL.BigStep` terms).
- Commands: `#lh_run` (`LambdaHoare/Run.lean`), `#lh_reify` (`LambdaHoare/Reify.lean`, kernel-checked theorems), `lh_reflect_roundtrip` (`LambdaHoare/Reflect.lean`).
- Checks: `scripts/check-mirror.py` (BigStep 39/39, evalExpr 11/11, evalBExpr 7/7, evalArgs 2/2, run propagation 10/10, operators 6/6, syntax declarations 79/79) with scenario tests `scripts/test-check-mirror.py`; `scripts/list-lhl-names.py` (177/177 LHL names resolve at the pin); both in CI.
- Differential suite (`tests/Differential*.lean`): 12 example programs on 38 input sets, and 200 programs from `scripts/gen-random-programs.py` (seed 20261216), all `LHL.checkProgram`-accepted. Total `differential: 212/212 agree`, `deterministic: 238/238`; 1000/1000 random expressions agree with `LHL.evalExpr`. BigStep constructor coverage: 37/39 from the random suite, 39/39 with the regression cases.
- Regression tests for what building found: a clause-level `_` shared across `std.map` iterations (two arrays of different sizes printed nothing); a missing cut in `lh.outcome.recorded` (spurious enumeration solutions); calls of undefined procedures; the wrong-derivation run. LHL's compiled evaluator panics on shift amounts near `2^64`, so the generator keeps shift amounts at the width boundaries.
- Lake rebuilds Lean modules when an `elpi/*.elpi` file changes (`input_dir elpiSources`).
- Measurements in `bench/results/M1.json` (`bench/M1.lean`): `#lh_run` on arrayMax 0.19 s (n = 4), 0.48 s (n = 64), 34 s (n = 1024); reflection 95–187 ms per program; reify 0.19 s (svBug), 0.36 s (searchProg), 158 s (factProg, five nested calls).
- Decisions: "Euclidean division and bitwise operators computed in ELPI clauses", "Mirror run, not only BigStep", "Reified derivations are checked by elaboration", "Spikes stay as the M0 record"; `tg.md/architecture/execution-layer.md`.
- Untrusted layer: M1's only theorems are the reified runs `exec.svBug_run` and `exec.search_run` (axioms `propext`, `Quot.sound`). A run is LHL's semantics of the program, not a statement that the program is correct.

## Site, logo and mini book (no OpenSpec change; documentation only), 2026-12-16

- `site/`: static project site for the volland.github.io section: landing page (how it works, Rust sneak peeks marked as a design preview, credits to Meta's LHL, ELPI, Charon/Aeneas, FPC, the author's Leanpub books), `site/book/` (*The Little Book of λHoare*, ten short chapters), German `impressum.html`, `datenschutz.html`, `agb.html` adapted from pavlyshyn.me (Impressum without the EU-Streitschlichtung paragraph; the EU ODR platform closed in July 2025).
- `site/assets/`: vector logo (`logo.svg`, `logo-mark.svg`, `logo-dark.svg`, `favicon.svg`): λ between Hoare-triple braces; brick and green follow the paper's certificate/unification colours.
- System fonts only and no third-party requests, so the Datenschutzerklärung's "no cookies, no external content" holds.

## M0 — Spikes (`m0-spikes`), 2026-12-16

- Workspace: Lake package `lambda-hoare` pinning LHL @1cd8c69 and lean-elpi v0.4.6 on Lean 4.35.0 (no Mathlib); `rust/` Lake package `lambda-hoare-rust` and Cargo workspace (`cargo-lh`, `lh-spec`); CI jobs for Track A and Track B (`.github/workflows/build.yml`).
- S1: LHL and lean-elpi import together; clean build 60 s.
- S2/S4: `deriving instance Elpi` clashes on LHL's constructor names, so reflection is by hand: `elpi/lh_ast.elpi` (type-prefixed AST) and `elpi/lh_reflect.elpi` (one reflect and one reify clause per constructor, through `lean.whnf`). All 12 example programs round-trip, checked by `lean.defeq` and `#guard`.
- S3: kernel refutation of `arrayMaxBuggy` takes 10–58 ms (`decide +kernel` fastest); `rfl` closes `evalExpr` premises over symbolic states. D5 confirmed.
- S5: Charon 0.1.343 extracts `sum`, `area`, `bump`; contracts reach LLBC as registered `lh::` tool attributes, which `lh-spec` now re-emits under `cfg(lh_verify)`.
- S6: an LLBC fragment (i32, enum, `Box`, `&mut`, heap, panics) as an LF signature exports to Lean; `reset (Opt::Some(Box::new(5)))` is certified and proved panic-free over all outcomes. Binders must be environment-style.
- Decisions recorded in `tg.md/decisions.md`; numbers in `bench/results/S1.json`–`S6.json`; `m1-execution-layer`, `m2-refutations`, `r1-llbc-semantics` and `r2-rust-translator` amended with the outcomes.
