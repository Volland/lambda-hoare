---
type: Decision
---
# Proposed decisions

Decisions proposed by the design of each OpenSpec change. None is accepted yet: each is accepted or rejected when its change is applied, then moved to [[decisions]].

## Charon JSON through one generic mapping

Charon's JSON becomes ELPI terms through one generic mapping; translator clauses then match on those terms.

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: proposed, from `openspec/changes/r2-rust-translator/design.md`.

## Unsupported constructs fail closed

A construct outside the supported subset hits a refusal clause that names it; the translator never guesses.

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: proposed, from `openspec/changes/r2-rust-translator/design.md`.

## Generics through monomorphize

Generic code is translated after Charon's `--monomorphize`.

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: proposed, from `openspec/changes/r2-rust-translator/design.md`.

## Specs read from source at Charon's spans

Specs are read from the source with `syn` at the spans Charon reports for each function, since attributes that expand to nothing never reach Charon.

- motivated_by:: [[decisions#Prusti-style contracts with a Lean escape hatch]]

Status: proposed, from `openspec/changes/r2-rust-translator/design.md`.

## Spec vocabulary as judgments in the signature

Spec helpers such as `ValsLen` and `ValsNth` are judgments in the LF signature, so specs and semantics share one vocabulary.

- motivated_by:: [[decisions#Prusti-style contracts with a Lean escape hatch]]

Status: proposed, from `openspec/changes/r2-rust-translator/design.md`.

## Rust WP written in Lean and proved sound

The Rust WP calculus is written in Lean and proved sound against the exported semantics, not exported from LF.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r3-rust-proof-rules/design.md`.

## Rust WP premises are the exported relations

The Rust WP's premises are the exported relations, inverted symbolically by `rs_inv`, with forward facts for bit arithmetic; no second, functional copy of the semantics. Amended on 2026-12-21 from functional evaluators.

- motivated_by:: [[decisions#Uniqueness by recursors and a mode analysis]]

Status: proposed, from `openspec/changes/r3-rust-proof-rules/design.md`.

## RsAnnots has the shape of LHL's Annots

Rust certificates, `RsAnnots`, have the shape of LHL's `Annots` without cuts: per function a contract and loop invariants in pre-order.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]
- motivated_by:: [[decisions#Certificates hold no cuts]]

Status: proposed, from `openspec/changes/r3-rust-proof-rules/design.md`.

## ELPI plans Rust proofs over symbolic states

In Rust proofs, ELPI answers a plan, Lean runs it, and symbolic values are free variables in states of concrete shape, split by the arguments' types. Amended on 2026-12-21 from `pi` eigenvariables in ELPI-built terms.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r3-rust-proof-rules/design.md`.

## Contracts are data over trace events

Assumed `std` contracts are data over trace events, each with a check, a check-iff lemma and a satisfiability lemma so it cannot be vacuous.

- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: proposed, from `openspec/changes/r4-std-contracts/design.md`.

## std conformance by recorded events

`std` contracts are tested against events recorded from the real `std`; the real `std` wins.

- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: proposed, from `openspec/changes/r4-std-contracts/design.md`.

## Case-study crates chosen by criteria first

The 2–3 case-study crates are chosen against written criteria before any work on them starts.

- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: proposed, from `openspec/changes/r4-std-contracts/design.md`.

## P1 plan revised after the editor review

P1's main baseline is the vcgen arm, run with and without LHL's cuts. Its hypotheses are restated so that each can fail, and its size test pairs each task with its VCGen reference.

- motivated_by:: [[decisions#P1 evaluates both without and with an LLM]] {note: "refines the measures; replaces the 'unification unaided' share with failure causes and side goals by kind"}
- motivated_by:: [[decisions#Certificates hold no cuts]] {note: "the cost of refusing cuts on chain n is now H3"}

Status: proposed, from the 2026-12-16 editor review (`paper/p1/reviews/editor-2026-12-16.md`); listed in the paper's §5.5.

The old H1 compared certificates with LHL's reference Hoare proofs, and none exist at `1cd8c69`: `refs/textbook/` holds opsem, vcgen and wp only. The old H2, and the old H1's "zero intermediate assertions", were true by construction. H4 targeted the weakest arm at five checks (hoare, 62.7 %) instead of vcgen (80.7 %). Accepting this needs new measurements in M3 and M5: chain n = 2…10 with tree, DAG and exported-script sizes; failure causes; side goals by kind; vcgen with and without cuts; Lean elaborations per `lh` check; frozen prompts.
