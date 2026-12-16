# Changelog

All notable changes to λHoare. Each entry names the OpenSpec change it applies.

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
- System fonts only and no third-party requests, so the Datenschutzerklärung's "no cookies, no external content" holds.

||||||| parent of 431dda9 (Apply and archive M2: refutations)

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
