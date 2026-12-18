## Why

R1 gives a trusted semantics, but a theorem needs a term in it. R2 builds the [[glossary#Rust image]] of a real crate function from Charon's LLBC, and the contract the user wrote on that function. The translator, `cargo lh` and `lh-spec` are **untrusted**: they add no trusted code and touch no trust base. A wrong image is caught by R1's conformance tests, where `rustc` and Miri win, and by Lean elaborating the generated file.

Track B, milestone **R2**. Depends on `r1-llbc-semantics`, and on `m0-spikes` for spike S5: the pinned Charon version and nightly, its JSON for three functions, and whether attributes survive. Trust base touched: none. The image and contracts are terms over the exported LLBC signature and `Statement.lean`.

## What Changes

- `rust/elpi/lh_rs_translate.elpi`: one clause per Charon LLBC JSON form, headed `% <Charon constructor> — <file>:<line>`, building LF objects of the R1 signature. Every Charon constructor outside R1's scope has an explicit refusal clause.
- `rust/crates/cargo-lh` (binary `cargo lh`, stable Rust, edition 2024, `#![forbid(unsafe_code)]`) does the following:
  - runs the pinned Charon (`--monomorphize`, `--no-dedup-serialized-ast`, other flags per S5) behind a subprocess;
  - turns the JSON into ELPI terms by one generic, lossless mapping;
  - runs the translator through lean-elpi's Rust binding (`leanelpi` 0.4.6);
  - writes `Image.lean` and `Spec.lean` per crate, and runs `lake env lean` on them;
  - reports structured errors (`--message-format json`).
- `rust/crates/lh-spec`: proc-macro attributes `requires`, `ensures`, `requires_lean` and `ensures_lean`, which expand to the unchanged item. Spec expressions are Rust expressions plus `old(e)`, `result`, `forall(|x: T| e)`, `exists(|x: T| e)` and `==>`.
- Spec reading: a proc macro that expands to nothing leaves no attribute for Charon to see. `cargo lh` therefore reads the attributes from source with `syn`, at the span Charon gives for each function. It uses Charon's `Attribute::Unknown` only if S5 shows the attribute survives.
- Spec translation: ELPI clauses turn the parsed spec into a `LambdaHoare.Rust.Contract`, using the same local-name mapping as the code. Raw Lean is elaborated by Lean and never read by ELPI.

## Capabilities

### New Capabilities
- `rs-translator`: Charon invocation, JSON to ELPI, translator clauses, refusals, Lean image output, `cargo lh` CLI and errors.
- `rs-contracts`: the `lh-spec` crate, spec reading, the spec language and its translation to `Contract`, and the Lean escape hatch.

## Decisions

- [[decisions#Charon front end with an ELPI translator]]
- [[decisions#Prusti-style contracts with a Lean escape hatch]]
- [[decisions#Rust scope is real crates]]
- [[decisions#Safe Rust with std as contract hypotheses]]
- [[constraints#Rust semantics is the exported signature]]

design.md proposes five decisions: generic JSON mapping, failing closed with refusal clauses, monomorphisation for generics, specs read from source by span, and spec vocabulary as signature judgments.

## Impact

- tg.md: `changes#R2 — Translator and contracts`, `decisions#Charon front end with an ELPI translator`, `decisions#Prusti-style contracts with a Lean escape hatch` (amended: specs read from source), `glossary#Rust image`.
- Requirements added: [[openspec:rs-translator#Pinned Charon extraction]], [[openspec:rs-translator#Lossless JSON terms]], [[openspec:rs-translator#One clause per Charon constructor]], [[openspec:rs-translator#Unsupported constructs fail closed]], [[openspec:rs-translator#Lean image output]], [[openspec:rs-translator#Translation conformance]], [[openspec:rs-translator#cargo lh command line]], [[openspec:rs-contracts#Spec attributes expand to nothing]], [[openspec:rs-contracts#Specs read from source]], [[openspec:rs-contracts#Spec expression language]], [[openspec:rs-contracts#Spec translation to Contract]], [[openspec:rs-contracts#Lean escape hatch]].
- Code: `rust/elpi/lh_rs_translate.elpi`, `rust/elpi/lh_rs_spec.elpi`, `rust/crates/{cargo-lh, lh-spec}`, `scripts/gen-rs-printer.py`, `rust/tests/Translate/`.

## Out of scope

Proof rules and certificates (R3), `std` contracts (R4), generic items that `--monomorphize` leaves polymorphic, trait objects, closures passed as `dyn Fn`, loop-invariant attributes in Rust (invariants are Lean certificates), and every construct that R1 excludes.
