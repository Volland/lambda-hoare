---
type: Decision
---
# Proposed decisions

Decisions proposed by the design of each OpenSpec change. None is accepted yet: each is accepted or rejected when its change is applied, then moved to [[decisions]].

## Refutation terms with an explicit entry state

Refutations apply `LHL.Interp.not_holds_of_runRefutes` with an explicit entry state, because `mkEntry` and `not_holds_of_runMain` are outside every method's import scope.

- motivated_by:: [[decisions#Refutation search with harvested constants]]

Status: proposed, from `openspec/changes/m2-refutations/design.md`.

## Postcondition witness by decided negation

A refutation shows the postcondition fails in three tiers: ELPI evaluation, Lean `decide`, or a hand-written witness (`lh_refute using tac`) for undecidable postconditions such as `kadaneB`'s.

- motivated_by:: [[decisions#Refutation search with harvested constants]]

Status: proposed, from `openspec/changes/m2-refutations/design.md`.

## Refutation search details

Amends the search decision: ties are ordered deterministically, array sizes fixed by the program are respected, fuel is `run`'s `n`, and spec constants are harvested after unfolding.

- motivated_by:: [[decisions#Refutation search with harvested constants]]

Status: proposed, from `openspec/changes/m2-refutations/design.md`.

## Assertions are ELPI functions over reflected states

Assertions are ELPI terms of type `term -> term` over reflected states, so intermediate assertions are solved by pattern unification under `pi`.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m3-proof-layer/design.md`.

## Second premise first

In `seq`, ELPI derives the second command before the first, so intermediate assertions are known when needed and the proof term stays linear on chains of sequences.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m3-proof-layer/design.md`.

## Loop invariants framed as in LHL's VCGen

Loop invariants carry their frame inline, as LHL's VCGen does, so one certificate serves all four methods.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]

Status: proposed, from `openspec/changes/m3-proof-layer/design.md`.

## Residual tactics fixed per method

Each method closes leftover goals with its own fixed closer drawn from its own scope, e.g. `wp_eval_omega` for WP and a simp-and-omega closer for Hoare.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m3-proof-layer/design.md`.

## Candidates filtered by execution in ELPI, retried in Lean

Candidate invariants are first filtered by running the program in ELPI, then retried in Lean, because lean-elpi cannot call `omega` from ELPI.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]

Status: proposed, from `openspec/changes/m3-proof-layer/design.md`.

## Arm check reuses LHL's check C7

A `#lh_arm_check` command repeats LHL's grader check C7 (constants in scope) on λHoare's own theorems.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m3-proof-layer/design.md`.

## VCs computed in ELPI, checked against vcj by defeq

ELPI computes the verification conditions; Lean checks them against LHL's generator `LHL.Vcgen.vcj` by definitional equality before they are discharged.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m4-vcgen-opsem/design.md`.

## Opsem through a Safe rule library proved by BigStep inversion

Opsem proofs go through a library of `Safe` rules proved by inverting `BigStep`, inlined for export, because the opsem scope excludes `WpD` and `Lib.Eval`.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m4-vcgen-opsem/design.md`.

## Certificate split for VCGen

For VCGen the certificate's table is used without `main`'s entry; `main` contributes only its invariants (the cuts passed to LHL are `[]`), and its spec is unused.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]
- motivated_by:: [[decisions#Certificates hold no cuts]]

Status: proposed, from `openspec/changes/m4-vcgen-opsem/design.md`.

## Export prints scripts with explicit intermediate assertions

Exported proofs are `refine` scripts that write the inferred intermediate assertions explicitly, re-elaborated under the task template's header.

- motivated_by:: [[decisions#P1 evaluates both without and with an LLM]]

Status: proposed, from `openspec/changes/m5-benchmarks/design.md`.

## The lh arm is graded in the Hoare arm

An `lh` certificate is turned into a proof by `lh_hoare` and graded against the Hoare task templates, so the `lh` arm is checked by Meta's own grader.

- motivated_by:: [[decisions#P1 evaluates both without and with an LLM]]

Status: proposed, from `openspec/changes/m5-benchmarks/design.md`.

## Grading runs in LHL's container image

Meta's grader sandbox (bwrap) is Linux-only and the owner's machine is macOS, so grading runs in the image built from LHL's `runner/Containerfile`.

- motivated_by:: [[decisions#LLM runs inside a Pro subscription]]

Status: proposed, from `openspec/changes/m5-benchmarks/design.md`.

## Preemption-bounded interleaving search

Interleavings switch threads only at steps that touch shared state, with iterative deepening on the number of switches.

- motivated_by:: [[decisions#Two tracks and two papers]]

Status: proposed, from `openspec/changes/m6-concurrency/design.md`.

## Concurrency witnesses replayed as Reach derivations

A buggy interleaving found by search is replayed as an explicit `Reach` derivation, from which LHLConc's refutation lemma gives a kernel-checked counterexample.

- motivated_by:: [[decisions#Two tracks and two papers]]

Status: proposed, from `openspec/changes/m6-concurrency/design.md`.

## RG certificates as a λHoare Lean structure

Rely-guarantee certificates (contracts, rely, guarantee, ghost state) are a λHoare Lean structure, `LambdaHoare.Conc.RGCert`.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]

Status: proposed, from `openspec/changes/m6-concurrency/design.md`.

## Atomic bodies proved by the WP proof layer

The sequential bodies of atomic blocks are proved with `lh_wp`, as LHL's rely-guarantee rules allow through their WP premise.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: proposed, from `openspec/changes/m6-concurrency/design.md`.

## Locals and loans are numbered

LLBC locals and loans are numbered, not bound; LF binders are kept for symbolic values in R3 proofs.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r1-llbc-semantics/design.md`.

## Integers are Nat bit patterns

Rust integers are `Nat` bit patterns computed by core `Nat` functions through lean-elpi's `#bridge`, which bridges only `Nat`.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r1-llbc-semantics/design.md`.

## Stuck states are an explicit fault

A stuck LLBC state is an explicit fault, so `Safe` can never hold vacuously.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r1-llbc-semantics/design.md`.

## Calls without a body read an external trace

Calls to functions without a body read events from an external trace; assumed contracts constrain the trace.

- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: proposed, from `openspec/changes/r1-llbc-semantics/design.md`.

## Statement file joins the Rust trust base

A small hand-written `Statement.lean` (`Safe`, `Contract`, `FnHolds`) joins the exported signature in the Rust trust base, because LF cannot state properties over all outcomes.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r1-llbc-semantics/design.md`.

## Conformance builds with overflow checks

Conformance tests build Rust with `overflow-checks = true`, so overflow panics in the reference as it faults in the semantics.

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: proposed, from `openspec/changes/r1-llbc-semantics/design.md`.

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

## Functional evaluators proved equal to the relations

Functional evaluators used by proofs are proved equal to the exported relations.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

Status: proposed, from `openspec/changes/r3-rust-proof-rules/design.md`.

## RsAnnots has the shape of LHL's Annots

Rust certificates, `RsAnnots`, have the shape of LHL's `Annots` without cuts: per function a contract and loop invariants in pre-order.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]
- motivated_by:: [[decisions#Certificates hold no cuts]]

Status: proposed, from `openspec/changes/r3-rust-proof-rules/design.md`.

## Symbolic values are eigenvariables

In Rust proofs, symbolic values are eigenvariables (`pi`) inside states of concrete shape.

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
