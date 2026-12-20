# Changelog

All notable changes to λHoare. Each entry names the OpenSpec change it applies.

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

## P1 — Paper revision after editor review (`p1-paper`), 2026-12-16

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
