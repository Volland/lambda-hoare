---
type: Concept
openspec: [rs-translator, rs-contracts]
---
# Rust translator

The untrusted Track B front end: `cargo lh` runs the pinned Charon, the ELPI translator turns its LLBC into images of R1's semantics, and ELPI clauses turn Prusti-style contracts into `Spec`s.

## Extraction and terms

`cargo lh extract` runs the Charon pinned in `rust/charon-version` and refuses output of another version; `cargo lh` then maps the JSON to `j.*` ELPI terms without knowing Charon's types.

- defines:: [[openspec:rs-translator#Pinned Charon extraction]]
- defines:: [[openspec:rs-translator#Lossless JSON terms]]
- defines:: [[openspec:rs-translator#cargo lh command line]]

The mapping is [[decisions#Charon JSON becomes ELPI terms by one generic mapping]]. Diagnostics are one JSON object per line with `--message-format json`, and the exit codes are 0, 1 (diagnostics about the crate) and 2 (the command could not run).

## Clauses and refusals

`rust/elpi/lh_rs_translate.elpi` has one clause per Charon constructor, translated or refused, and runs in the compiled `lh-rs` executable; `scripts/check-rs-translator.py` checks the coverage against the pin.

- defines:: [[openspec:rs-translator#One clause per Charon constructor]]
- defines:: [[openspec:rs-translator#Unsupported constructs fail closed]]

The decisions: [[decisions#Unsupported constructs fail closed]], [[decisions#Generics through Charon's monomorphisation]] and [[decisions#ELPI runs in a compiled Lean executable]]. `rust/docs/translator.md` lists what is refused.

## Images and conformance

Each function becomes `rust/out/<crate>/Image/<f>.lean` (`f.table`, `f.id`, `f.image`), elaborated against the export and run against rustc and Miri by R1's conformance runner.

- defines:: [[openspec:rs-translator#Lean image output]]
- defines:: [[openspec:rs-translator#Translation conformance]]

A theorem about an image is about the program under our semantics and this translation; conformance can only fail to refute both.

## Contracts

`#[lh_spec::requires(..)]` and its relatives reach Charon as `lh::` tool attributes; `rust/elpi/lh_rs_spec.elpi` turns them into `f.spec : Spec`, and conformance checks each quantifier-free clause against a Rust evaluator.

- defines:: [[openspec:rs-contracts#Spec attributes are inert on stable]]
- defines:: [[openspec:rs-contracts#Specs read from Charon's output]]
- defines:: [[openspec:rs-contracts#Spec expression language]]
- defines:: [[openspec:rs-contracts#Spec translation to Spec]]
- defines:: [[openspec:rs-contracts#Generated contracts are checked against the source spec]]
- defines:: [[openspec:rs-contracts#Lean escape hatch]]

The decisions: [[decisions#Contracts reach Charon as registered tool attributes]], [[decisions#Contracts read numbers through views in the statement file]] and [[decisions#Contracts are decidable and checked against Rust evaluators]]. `rust/docs/contracts.md` is the user's guide.
