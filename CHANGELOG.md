# Changelog

All notable changes to λHoare. Each entry names the OpenSpec change it applies.

## R1b — LLBC metatheory (`r1b-llbc-metatheory`), 2026-12-18

- **Determinism**: `Llbc.exec_deterministic` (no axioms). `scripts/gen-exec-facts.py` runs a groundness mode analysis of the signature (224 judgments moded, 203 with outputs) and generates `rust/LambdaHoareRust/Det.lean`: one uniqueness theorem per judgment reachable from `exec`. They are proved per mutual block by the export's recursors (`det_rec`) and an inversion tactic (`det_tac`, `DetTac.lean`), in about 8 s.
- **Interpreter**: the same script generates `ExecFn.lean`, a proof-carrying interpreter with one function per judgment. `exec? fuel F s st` drops the derivation, and `exec?_sound` follows. `exec? 10` on a call of `f() { loop { break 3 } }` gives `some (o_fault f_stuck)`.
- **Statement theorems** (`rust/tests/Semantics.lean`):
  - `get_in_safe`: `Safe` for `get` on `[1, 2]` with `i = 1`.
  - `push2_holds`: `FnHolds` for `push2` under the test contract of `vec_push`, for every trace and every `Vec<u32>`, proved by `inv_tac` over a symbolic vector.
  - Both depend on `propext` only.
- **Finding**: with any `Val` as element, `push2` can end in `co_fault f_stuck` (vector `[v_mloan 0]`). `push2Spec` now admits `u32` elements only, by the owner's decision.
- **Split**: totality of `exec?` on loop-free code, totality of the expression judgments and the missing-fault-rule mutation test move to a new change, R1c.
- Not refuted ≠ correct: these theorems are about programs under our semantics, which is conformance-tested against rustc and Miri.

## R2 — Translator and contracts (`r2-rust-translator`), 2026-12-18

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

## R1 — LLBC semantics (`r1-llbc-semantics`), 2026-12-18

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

## M6c — Measured interleaving search (`m6c-conc-search`), 2026-12-17

- **Baseline** (`bench/results/M6c.json`): along the gcNoShade witness, the liveness canonicalisation took 70 ms of the visited key's time per configuration. It now computes each `while tt` loop's live-in set once at setup, which brings it to 21 ms (`elpi/lh_conc_search.elpi`).
- From the known entry state, the search still expands about one configuration per 1.4 s and does not reach the witness in 900 s.
- **Scope amended** (owner's decision): unaided discovery of the GC mutants is deferred. Both stay refuted from given witnesses, which the kernel checks like found ones.
- **Tests**: `tests/ConcRefute.lean` gives the same results with the memo, and `bench/tests/test_m6c.py` checks the baseline.

## M6b — Rely-guarantee proofs (`m6b-conc-rg`), 2026-12-17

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

## M6 — Concurrency (`m6-concurrency`), 2026-12-17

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

## M5 — Benchmarks (`m5-benchmarks`), 2026-12-16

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

## M4 — VCGen and opsem (`m4-vcgen-opsem`), 2026-12-16

- `lh_vcgen` (`LambdaHoare/Vcgen.lean`, `elpi/lh_vcgen.elpi`) proves `LHL.Vcgen.ProgramProvable` by `ProgramProvable.intro A invs [] procs main` from the M3 certificates. ELPI mirrors LHL's `annotAux` (15 equations), `vcj` (16) and `rel` (15) clause by clause, keeping LHL's markers. It computes each body's conditions and a proof skeleton. Lean checks the conditions against `vcj` by definitional equality before building any proof: 3–6 ms per body. A mismatch names the first marker path (`vc mismatch at main/while1/wframe`), and a fault-injection option keeps that path tested. Residual goals are tagged as LHL names them (`main.while1.inductive`) and go through LHL's `vc_gen`, `vc_intros` and `vc_entry`, then `vc_arith | omega | simp_all`, then `using`. Options `lh.discharge`, `trace.lh.bench`; tactics `lh_goal_tags`, `lh_vcgen_close`. Errors follow M3's format and point to `docs/vcgen.md#loops`, `#calls` and `#residual-goals`.
- `lh_opsem` (`LambdaHoare/Opsem.lean`, `elpi/lh_opsem.elpi`, rule library `LambdaHoare/Opsem/Rules.lean`, 555 lines, imports only `LHL.Opsem.Scope`) proves `LHL.Holds` within the opsem scope. M3's WP clauses build a `SafeD` derivation; a table maps each `WpD` rule to its `SafeD` rule. `safe_of` makes it `LHL.Safe` by induction on `BigStep`, inverting each of the 39 constructors once. Calls go through contracts (`procHolds_of_bodies`, by induction on call depth).
- Theorems (all axiom-clean; each passes `#lh_arm_check` for its arm):
  - `arrayMax`, `factProg`, `clampProg` and `searchProg` in VCGen (`tests/Vcgen.lean`). `using` is needed by three programs; `arrayMax` uses LHL's own exit proof.
  - The same four plus `svSafe` in opsem (`tests/Opsem.lean`).
  - The regression `store_oob_unsafe`.
  - `tests/Axioms.lean` checks that the public theorems of `Rules.lean` and `Vcgen.lean` use only `propext`, `Classical.choice` and `Quot.sound`.
- Scripts: `check-mirror.py --vcgen` (`vcj 16/16, rel 15/15, annotAux 15/15`) and `--opsem` (`BigStep 39/39 inverted`), with scenario tests; `list-lhl-names.py` 412/412.
- `bench/run_m4.py` writes `bench/results/M4.json`. 9/9 theorems checked.
  - VCGen: proof-term DAG 7330–14149 nodes against LHL's reference proofs' 7936–10814; kernel 43–132 ms.
  - Opsem: 1839–10439 nodes against LHL's hand proofs' 782–3779.
  - `opsem_rules_lines` 555 (at most 600).
- Decisions accepted:
  - The three D-M4 decisions.
  - Opsem rules built as an inductive `SafeD` with one soundness theorem, instead of one `safe_*` lemma per command.
  - The arm check counts realized lemmas (`congr_simp`, `splitter`, `_simp_<n>`, …) as their definition's when realized in another module.
  - Seven scenarios amended to the layers as built (decision "M4 scenarios amended to the built layers"). Among them, the non-inductive-invariant example now uses a genuinely non-inductive invariant.
- Docs: `docs/vcgen.md`, `docs/opsem.md`, `tg.md/architecture/vcgen-rules.md`, `opsem-rules.md`.
- Each theorem is about the program under LHL's semantics (LHL @1cd8c69), checked by the kernel.

## M3 — Proof layer: WP and Hoare (`m3-proof-layer`), 2026-12-16

- `lh_wp` and `lh_hoare` (`LambdaHoare/WP.lean`, `LambdaHoare/Hoare.lean`, driver `LambdaHoare/Proof.lean`) prove `LHL.WP.ProgramProvable` and `LHL.Hoare.ProgramProvable`. ELPI builds the derivation, one clause per `WpD` constructor (`elpi/lh_wp.elpi`) and per `HoareP` constructor through LHL's backward rules (`elpi/lh_hoare.elpi`). Every intermediate assertion is inferred by unification (second premise first). Lean closes the residual goals with a fixed list per method, then the optional `using tac`. Syntax: `cert:=`, `candidates:=`, `using`; options `trace.lh.proof`, `lh.print_term`, `lh.errors.json`, `lh.maxCandidates`.
- Certificates are LHL `Annots` values (`certs/`, `LambdaHoare/Cert.lean`, `elpi/lh_cert.elpi`). They hold invariants matched to loops in pre-order and framed as LHL's VCGen frames them, plus contracts inlined into the term. Cuts, `arity := false`, unused or missing invariants, irreducible constants and missing callee contracts are refused before any proof is built, with the entry named. Candidate lists (`LambdaHoare/Candidates.lean`) are filtered by loop count and by runs of LHL's `evalExpr`/`evalBExpr` on small entry states, then tried in order.
- Theorems (all axiom-clean, each passing `#lh_arm_check` for its arm): `svSafe`, `arrayMax`, `factProg`, `clampProg` and `searchProg` in both methods (`tests/WP.lean`, `tests/Hoare.lean`), plus `chain3_wp_ok`, regressions and certificate tests. `using` is needed by `arrayMax`, `factProg` and `searchProg`. `searchSpec` and `findSpec` (`tests/Specs.lean`) were reviewed by the owner.
- Structured errors: rule and premise, position (`main/while1`), certificate entry, goal, tactics tried and a `docs/proof-layer.md` anchor, as text or JSON (`tests/Errors.lean`). `#lh_cert_audit`, `#lh_term_size` and `#lh_count` are in `LambdaHoare/Audit.lean`.
- Scripts: `check-mirror.py --proof` (`WpD 17/17, HoareP 15/15`) with scenario tests; `list-lhl-names.py` reads the proof-layer headers and `certs/` (328/328). `bench/run_m3.py` writes `bench/results/M3.json`: 10/10 program theorems checked, intermediate assertions in certificates 0, cuts 0. `chain n` for n = 3…7: rule applications 18→34 (linear), residual goals 16→256 (`2^(n+1)`, one per path without cuts), 4 s → 776 s.
- Decisions accepted: the six D-M3 decisions, and the amendment of ten scenarios to the proof layer as built (decision "M3 scenarios amended to the built proof layer"). Among them: the chain scenario now measures linear rule applications rather than a linear term. The candidate filter runs in Lean, not ELPI. Proof terms are elaborated Lean source, not `{{ }}` quotations. Also added: `tg.md/architecture/wp-rules.md`, `hoare-rules.md` and `docs/proof-layer.md`. ELPI `@tg` annotations now use block comments, which `tg` reads.
- Each theorem is about the program under LHL's semantics (LHL @1cd8c69), checked by the kernel.

## M2 — Refutations (`m2-refutations`), 2026-12-16

- `lh_refute` (`LambdaHoare/Refute.lean`, `elpi/lh_search.elpi`) closes `¬ LHL.Holds S P` through `LHL.Interp.not_holds_of_runRefutes` with an explicit entry state. Options `(fuel := N)`, `(timeout := S)`, `(trace := true)`, `using tac`; `lh_refute?` prints the term as Lean source.
- Search (ELPI): domain `-3..3` plus program and spec constants ±1 plus BitVec boundaries per width. Candidates go smallest total absolute value first, with fuel `100 → 1000 → 10000` and a havoc oracle (`srch`) filling M1's `lh.havoc.choose`. The precondition is reflected and evaluated in ELPI, or decided by a compiled Lean `Decidable` instance, or refused. Programs with a fixed array of more than 1024 cells are not searched, and the report says so.
- Driver (Lean): reads ELPI's solutions lazily, keeps the wall-clock limit, decides `pre`/`post` with compiled closures, and re-runs every candidate with LHL's interpreter. A difference stops the tactic with `mirror disagreement` (regression `svSafe/oracle-99` in `tests/Differential.lean`). The term is elaborated in ELPI and again in the goal's context.
- Theorems (27, all axiom-clean): the four LHL examples (`tests/Refute.lean`), the 23 Textbook-83 negatives (`tests/RefuteTextbook/`), and `ArrayMaxA`'s printed proof spliced into LHL's task template (`tests/RefuteSplice/ArrayMaxA.lean`). Witness tiers on Textbook: 0 (fault) 8, 1 (decided `¬ post`) 13, 2 (`simp`/`omega`) 1 (`naiveMatchB`), 3 (`using`) 1 (`kadaneB`).
- `tests/RefuteScope.lean` audits every refutation's constants against the arm scope's import closure and checks the splice. `tests/RefuteFailures.lean` covers the failure reports. The timeout scenario runs on a havoc-in-a-loop program, because `ArrayMaxB`'s bounded space is exhausted in 0.2 s (spec scenario amended). `tests/RefuteDomain.lean` pins the domains.
- `bench/refute_tasks.py` writes `bench/results/M2.json`: Textbook `23/23`. SVD-100 negatives measured, not required: 4/20 refuted (four recursive programs). The 16 others are "not refuted", with their reports: eight declare arrays of more than 1024 cells (up to 200000), eight time out at 10 s. "Not refuted" is never "correct".
- Decisions: "Refutation terms with an explicit entry state", "Postcondition witness by decided negation", "Refutation search details" (moved from proposed and accepted); `tg.md/architecture/refutations.md`. The term is built as Lean source and elaborated, not as `{{ }}` quotations: quotations elaborate in the query's private state.
- Each refutation is a theorem about the program under LHL's semantics (LHL @1cd8c69), checked by the kernel.

## Site, logo and mini book (no OpenSpec change; documentation only), 2026-12-16

- `site/`: static project site for the volland.github.io section: landing page (how it works, Rust sneak peeks marked as a design preview, credits to Meta's LHL, ELPI, Charon/Aeneas, FPC, the author's Leanpub books), `site/book/` (*The Little Book of λHoare*, ten short chapters), German `impressum.html`, `datenschutz.html`, `agb.html` adapted from pavlyshyn.me (Impressum without the EU-Streitschlichtung paragraph; the EU ODR platform closed in July 2025).
- `site/assets/`: vector logo (`logo.svg`, `logo-mark.svg`, `logo-dark.svg`, `favicon.svg`): λ between Hoare-triple braces; brick and green follow the paper's certificate/unification colours.
- Deployment: `.github/workflows/pages.yml` publishes `site/` to GitHub Pages on pushes to `main`, served at `lhoare.lean4knowledge.com` (`site/CNAME`); README links the site and the mini book.
- `lhoare.lean4knowledge.com` is proxied by Cloudflare; the Datenschutzerklärung names Cloudflare as processor (CDN, Network Error Logging, DPF transfer) in a new § 3.
- `site/papers.html`: titles and status of P1 and P2 (in preparation, no abstracts or PDFs before publication) and LHL's report; linked from the navigation.
- Site brought up to M4: status table (M1–M4 results, the SVD-100 "not refuted" count); the agent comparison corrected (LHL's Hoare/WP assertions are already metavariables; the gain is that no agent drives the derivation); `chain n` numbers as measured in M3; Rust peeks use `#[lh_spec::requires]`/`ensures` and the `cfg(lh_verify)` tool-attribute route (decision "Contracts reach Charon as registered tool attributes").
- P1 preprint linked: `site/papers.html` gives the Zenodo record, version DOI 10.5281/zenodo.25303799, concept DOI 10.5281/zenodo.25303798 and BibTeX; landing page and mini-book sources cite it.
- README: status updated to Track A built through M4 (Track B at spikes), P1 preprint DOI in the header, a Papers section with both DOIs and BibTeX.
- README "The idea" reworded to match the P1 preprint: LHL's three logics are sound and relatively complete plus an operational method; in Hoare/WP the assertions are already metavariables and the agent drives the derivation; "only invariants and contracts" is stated as an aim, with closer failures reported by cause.
- System fonts only and no third-party requests, so the Datenschutzerklärung's "no cookies, no external content" holds.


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

## M0 — Spikes (`m0-spikes`), 2026-12-16

- Workspace: Lake package `lambda-hoare` pinning LHL @1cd8c69 and lean-elpi v0.4.6 on Lean 4.35.0 (no Mathlib); `rust/` Lake package `lambda-hoare-rust` and Cargo workspace (`cargo-lh`, `lh-spec`); CI jobs for Track A and Track B (`.github/workflows/build.yml`).
- S1: LHL and lean-elpi import together; clean build 60 s.
- S2/S4: `deriving instance Elpi` clashes on LHL's constructor names, so reflection is by hand: `elpi/lh_ast.elpi` (type-prefixed AST) and `elpi/lh_reflect.elpi` (one reflect and one reify clause per constructor, through `lean.whnf`). All 12 example programs round-trip, checked by `lean.defeq` and `#guard`.
- S3: kernel refutation of `arrayMaxBuggy` takes 10–58 ms (`decide +kernel` fastest); `rfl` closes `evalExpr` premises over symbolic states. D5 confirmed.
- S5: Charon 0.1.343 extracts `sum`, `area`, `bump`; contracts reach LLBC as registered `lh::` tool attributes, which `lh-spec` now re-emits under `cfg(lh_verify)`.
- S6: an LLBC fragment (i32, enum, `Box`, `&mut`, heap, panics) as an LF signature exports to Lean; `reset (Opt::Some(Box::new(5)))` is certified and proved panic-free over all outcomes. Binders must be environment-style.
- Decisions recorded in `tg.md/decisions.md`; numbers in `bench/results/S1.json`–`S6.json`; `m1-execution-layer`, `m2-refutations`, `r1-llbc-semantics` and `r2-rust-translator` amended with the outcomes.
