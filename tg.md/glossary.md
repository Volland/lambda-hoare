---
type: Concept
openspec: [lh-proof-layer, lh-certificates, lh-vcgen, lh-opsem]
---
# Glossary

Domain terms with one exact meaning in λHoare. Docs, code, specs and the paper use these words only in this sense.

## LHL

Leanified Hoare Logic: Meta's small imperative language, big-step semantics and four proof methods in Lean 4 (arXiv 2612.19763). Its `Core.lean` is λHoare's semantics of record.

## λHoare

This project: LHL's semantics and proof methods restated as λProlog clauses running in Lean through lean-elpi, where every result is checked by the Lean kernel.

## Method

One of LHL's ways of proving a program correct: opsem, Hoare, WP or VCGen (and conc-opsem, conc-rg for concurrency). LHL's benchmark files call a method an *arm*.

Each method has its own judgment (`Holds`, `HoareP`, `WpD`, VCGen conditions) and its own `ProgramProvable`, proved equivalent to `Holds`. λHoare proves all four from one certificate: `lh_opsem`, `lh_hoare`, `lh_wp`, `lh_vcgen`.

conc-opsem states `LHL.Conc.CHolds` over interleavings; λHoare refutes it (`lh_conc_refute`) and does not prove it. conc-rg states `LHL.Conc.RG.ProgramProvable`; λHoare proves it with `lh_rg` from an `RGCert` (M6b).

## Execution layer

The part of λHoare that runs programs: a first-order mirror of `evalExpr` and `BigStep` used to interpret programs and search for counterexamples.

## Proof layer

The part of λHoare that proves programs: higher-order ELPI clauses, one per rule of a method's judgment, that build that judgment's proof term. `lh_wp` and `lh_hoare` (M3), `lh_vcgen` and `lh_opsem` (M4) are its tactics; see [[wp-rules]], [[hoare-rules]], [[vcgen-rules]] and [[opsem-rules]].

For VCGen the clauses compute LHL's verification conditions (`vcj`) and a proof skeleton, checked against `vcj` by definitional equality; for opsem they are the WP clauses read over `SafeD`, whose soundness inverts `BigStep`.

## Intermediate assertion

An assertion that a rule needs but the program does not give: `M` in `WpD.seq`, `R` in `HoareP.seq`, the precondition of a sub-command. λHoare infers it by unification.

It is distinct from a [[glossary#Certificate]] entry, which a person or an LLM must supply because no unification can find it.

## Certificate

The creative part of a proof, given as data: loop invariants and procedure contracts, as a value of LHL's `Annots` type with no [[glossary#Cut]]. It is untrusted and may hold several candidates, filtered by execution and tried in order.

## Cut

An assertion at the join after a conditional, held in the `cuts` field of LHL's `ProcAnn`. It is an [[glossary#Intermediate assertion]], so λHoare certificates hold none: every λHoare tactic refuses a `some` cut.

## Panic freedom

A Rust function never panics: no overflow, out-of-bounds index, division by zero or failed `unwrap`. It corresponds to LHL's absence of faults, the "safe" half of `Holds`.

## Rust image

The term, in λHoare's Rust semantics, that the translator produces from a Rust function. Every Rust theorem is stated about the image; how faithful the image is gets settled outside the kernel, by conformance tests.

## Assumed contract

A contract for a function λHoare does not verify, such as `Vec::push` or a dependency using `unsafe`, that a theorem takes as a hypothesis. It is never an `axiom`.

Not to be confused with a [[glossary#Certificate]] contract, which the proof layer checks against the function's body.

## Refutation

A kernel-checked proof of `¬ LHL.Holds spec prog`, built from one run of the program that faults or breaks the postcondition, through LHL's `not_holds_of_runRefutes`.

For a concurrent program it is a proof of `¬ LHL.Conc.CHolds spec prog`, built from one interleaving as an explicit `Reach` chain (`lh_conc_refute`). Its search is bounded by preemptions, a segment bound, fuel and a budget, so "not refuted" covers only those bounds.

A failed search for a refutation is not evidence of correctness: "not refuted" never means "correct".

`lh_refute` (M2) finds and builds them; see [[refutations]].
