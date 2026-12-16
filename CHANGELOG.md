# Changelog

All notable changes to λHoare. Each entry names the OpenSpec change it applies.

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
