---
type: Change
---
# Changes

The OpenSpec changes of λHoare, one per milestone, each with the decisions it realizes. Status follows the change: proposed, applied, archived.

## M0 — Spikes

Six spikes remove the risks before any design is fixed: the build, reflection, kernel reduction speed, unfolding, Charon (S5) and the LF export of LLBC (S6).

- cites:: [[decisions#Two layers in ELPI over the LHL kernel]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Charon front end with an ELPI translator]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Rust semantics as an LF signature on LLBC]] {intent: usesConclusionsFrom}
- cites:: [[decisions#One repository at Volland/lambda-hoare]] {intent: usesConclusionsFrom}

- cites:: [[decisions#Workspace pins confirmed by S1]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Reflection of LHL syntax by hand]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Refutations by kernel decide confirmed by S3]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Contracts reach Charon as registered tool attributes]] {intent: usesConclusionsFrom}
- cites:: [[decisions#LLBC semantics as an environment-style LF signature]] {intent: usesConclusionsFrom}

OpenSpec change m0-spikes, Track A. Status: archived, 2026-12-16 (`openspec/changes/archive/2026-12-16-m0-spikes/`). All six spikes met their "done when" conditions; S2's derive route failed and switched to reflection by hand. Numbers in `bench/results/S1.json`–`S6.json`.

## M1 — Execution layer

The first-order ELPI mirror of `evalExpr` and `BigStep`, the `#lh_run` command, the mirror check and the differential suite against LHL's interpreter.

- cites:: [[decisions#Two layers in ELPI over the LHL kernel]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Euclidean division and bitwise operators computed in ELPI clauses]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Mirror run, not only BigStep]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Reified derivations are checked by elaboration]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Spikes stay as the M0 record]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-16-m1-execution-layer/`, Track A, capability `lh-exec`. Status: archived, 2026-12-16. Mirror coverage BigStep 39/39, run propagation 10/10. The examples and generated programs agree with `LHL.Interp.run` (212/212), and the generated expressions with `LHL.evalExpr` (1000/1000). See [[execution-layer]].

## M2 — Refutations

`lh_refute`: bounded search over harvested inputs and havoc values, closed through LHL's `not_holds_of_runRefutes` into a kernel-checked `¬ Holds`.

- cites:: [[decisions#Refutation search with harvested constants]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Refutation terms with an explicit entry state]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Postcondition witness by decided negation]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Refutation search details]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Refutation terms elaborated from source, checked in Lean]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m2-refutations/`, Track A, capability `lh-refute`. Status: archived, 2026-12-20. 28 refutation theorems (4 examples, 23/23 Textbook-83 negatives, the spliced `arrayMaxA`), axiom-clean and inside every arm's scope; SVD-100 negatives measured: 4/20 refuted; the rest "not refuted". See [[refutations]].

## M3 — Proof layer: WP and Hoare

The higher-order proof layer: one clause per `WpD` and `HoareP` rule emitting proof terms, intermediate assertions by unification, certificates read from LHL `Annots`.

- cites:: [[decisions#Two layers in ELPI over the LHL kernel]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Certificates are LHL Annots in Lean files]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Assertions are ELPI functions over reflected states]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Second premise first]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Loop invariants framed as in LHL's VCGen]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Residual tactics fixed per method]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Candidates filtered by execution, retried in Lean]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Arm check reuses LHL's check C7]] {intent: usesConclusionsFrom}
- cites:: [[decisions#M3 scenarios amended to the built proof layer]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m3-proof-layer/`, Track A, capabilities `lh-proof-layer`, `lh-certificates`, `lh-wp`, `lh-hoare`. Status: archived, 2026-12-20. `lh_wp` and `lh_hoare` prove `svSafe`, `arrayMax`, `factProg`, `clampProg` and `searchProg` from certificates with invariants and contracts only (no intermediate assertion), each axiom-clean and inside its arm; `using` is needed by three programs. Measurements in `bench/results/M3.json`. See [[wp-rules]], [[hoare-rules]].

## M4 — VCGen and opsem

VCGen conditions computed in ELPI and checked against LHL's generator `vcj` by definitional equality, and opsem proofs built from `BigStep` directly.

- cites:: [[decisions#Two layers in ELPI over the LHL kernel]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Certificates are LHL Annots in Lean files]] {intent: usesConclusionsFrom}
- cites:: [[decisions#VCs computed in ELPI, checked by definitional equality against vcj]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Opsem through a Safe rule library proved by BigStep inversion]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Certificate split for VCGen]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Opsem rules as an inductive with one soundness theorem]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Realized lemmas count as their definition's]] {intent: usesConclusionsFrom}
- cites:: [[decisions#M4 scenarios amended to the built layers]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m4-vcgen-opsem/`, Track A, capabilities `lh-vcgen`, `lh-opsem`. Status: archived, 2026-12-20. `lh_vcgen` proves `LHL.Vcgen.ProgramProvable` and `lh_opsem` proves `LHL.Holds` for `arrayMax`, `factProg`, `clampProg` and `searchProg` (and `svSafe` in opsem) from the M3 certificates, each axiom-clean and inside its arm; the ELPI conditions agree with `vcj` on every body. Measurements in `bench/results/M4.json`. See [[vcgen-rules]], [[opsem-rules]].

## M5 — Benchmarks

Proof export into LHL's task format, the no-LLM evaluation, and the same-model agent comparison through a headless Claude Code adapter.

- cites:: [[decisions#P1 evaluates both without and with an LLM]] {intent: usesConclusionsFrom}
- cites:: [[decisions#LLM runs inside a Pro subscription]] {intent: usesConclusionsFrom}
- cites:: [[decisions#LHL's license limits P1 to the no-LLM evaluation]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Export prints scripts with explicit intermediate assertions]] {intent: usesConclusionsFrom}
- cites:: [[decisions#The lh arm is graded in the Hoare arm]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Grading runs LHL's grader unchanged]] {intent: usesConclusionsFrom}
- cites:: [[decisions#M5 scenarios amended to the built benchmark]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m5-benchmarks/`, Track A. Status: archived, 2026-12-20. No-LLM evaluation: hoare 19/61, vcgen 19/61, lh 19/61, wp 5/61, graded by LHL's grader; the LLM evaluation is built and gated off by the license decision. See [[benchmarks]].

## M6 — Concurrency

Concurrency bugs found by backtracking over interleavings of LHL's concurrent semantics, as kernel-checked refutations.

- cites:: [[decisions#Two tracks and two papers]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Preemption-bounded interleaving search]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Concurrency witnesses replayed as Reach derivations]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Refutation search with harvested constants]] {intent: usesConclusionsFrom}
- cites:: [[decisions#M6 split and scenarios amended]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m6-concurrency/`, Track A. Status: archived, 2026-12-20. Split (human decision, adopted from main's run of 2026-12-17): the rely-guarantee half moved to [[changes#M6b — Rely-guarantee proofs]], the unaided GC search to [[changes#M6c — Faster interleaving search]].

## M6b — Rely-guarantee proofs

Rely-guarantee proof terms for parallel quicksort and the coarse GC from certificates, graded in the conc-rg arm; split from M6 with its requirements unchanged.

- cites:: [[decisions#Certificates are LHL Annots in Lean files]] {intent: usesConclusionsFrom}
- cites:: [[decisions#RG certificates as a λHoare Lean structure]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Atomic bodies proved by WP derivations]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Locked proved with lock-holding cuts]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m6b-conc-rg/`, Track A. Status: archived, 2026-12-20. `parallelQuickSort` and `gcCoarse` are proved by `lh_rg` and pass LHL's grader in conc-rg (`bench/results/M6b.json`). The scenario *Lock with a ghost* was amended to allow lock-holding cuts, by the owner's decision.

## M6c — Faster interleaving search

Unaided refutation of the two unsafe GC mutators, which M6 refutes only from given witnesses because its search is too slow to reach them.

- cites:: [[decisions#Preemption-bounded interleaving search]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Interleaving search scoped to a measured speedup]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-m6c-conc-search/`, Track A. Status: archived, 2026-12-20, scope amended by the owner's decision (taken on main on 2026-12-17, confirmed here on 2026-12-20): the search is profiled, its visited key memoises `while tt` liveness (70 ms to 21 ms per configuration), and the GC mutants stay refuted from given witnesses (`bench/results/M6c.json`).

## R1 — LLBC semantics

The safe-Rust semantics as an LF signature on Charon's LLBC, exported to Lean as the Track B trusted base, with an interpreter and conformance against rustc and Miri.

- cites:: [[decisions#Rust semantics as an LF signature on LLBC]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Safe Rust with std as contract hypotheses]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Locals and loans are numbered]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Machine integers are fixed-width bit strings]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Stuck states are faults]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Calls without a body read an external trace]] {intent: usesConclusionsFrom}
- cites:: [[decisions#A hand-written statement file joins the trust base]] {intent: usesConclusionsFrom}
- cites:: [[decisions#LF premises are written in search order]] {intent: usesConclusionsFrom}
- cites:: [[constraints#Conformance runs with overflow checks]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-20-r1-llbc-semantics/`, Track B. Status: archived, 2026-12-20. The owner reviewed and approved the trusted base on main (2026-12-18), and adopted it for the `site` line on 2026-12-20. Conformance on seed 0 agrees on 856 of 856 inputs with rustc and Miri, which is not a proof of adequacy. Determinism, `exec?` and totality moved to R1b by the owner's decision. See [[rust-semantics]].

## R1b — LLBC metatheory

Determinism of `Exec`, a fuel-indexed `exec?` proved sound, and the positive statement theorems (`Safe` for `get`, `push2_holds`), split out of R1.

- cites:: [[decisions#Stuck states are faults]] {intent: usesConclusionsFrom}
- cites:: [[decisions#LF premises are written in search order]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-21-r1b-llbc-metatheory/`, Track B. Status: archived, 2026-12-21 (adopted from main's run of 2026-12-18). Totality moved to R1c and push2's precondition was narrowed to `Vec<u32>`, both by the owner's decision. See [[decisions#Uniqueness by recursors and a mode analysis]] and [[decisions#exec? is a generated proof-carrying interpreter]].

## R1c — LLBC totality

Totality of `exec?` on loop-free code and of the expression judgments, and the missing-fault-rule mutation test, moved out of R1b.

- cites:: [[decisions#Totality is over well-formed inputs]] {intent: usesConclusionsFrom}
- cites:: [[decisions#exec? is a generated proof-carrying interpreter]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Stuck states are faults]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-23-r1c-llbc-totality/`, Track B. Status: archived, 2026-12-23. `exec?_loopfree_total` and the four expression theorems are proved by hand over well-formed inputs; lean-elpi's `#total` rejects the four families because of their premise order. Deleting `binop_div_zero` breaks the proof.

## R2 — Translator and contracts

ELPI clauses translating Charon's LLBC JSON, the `cargo lh` driver and the `lh-spec` attribute crate for Prusti-style contracts.

- cites:: [[decisions#Charon front end with an ELPI translator]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Prusti-style contracts with a Lean escape hatch]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Contracts reach Charon as registered tool attributes]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Charon JSON becomes ELPI terms by one generic mapping]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Unsupported constructs fail closed]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Generics through Charon's monomorphisation]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Contracts read numbers through views in the statement file]] {intent: usesConclusionsFrom}
- cites:: [[decisions#ELPI runs in a compiled Lean executable]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Contracts are decidable and checked against Rust evaluators]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-21-r2-rust-translator/`, Track B. Status: archived, 2026-12-21 (adopted from main's run of 2026-12-18). `cargo lh` translates the eight functions of `rust/examples/s5` and refuses the fixtures' inline assembly, still-generic item and bad specs. Conformance on seed 0 agrees on 1712 of 1712 inputs on the translated images (rustc, Miri), and 1765 of 1765 spec-clause checks agree between Rust and Lean, which is not a proof of adequacy. The owner reviews the `Statement.lean` extension. See [[rust-translator]].

## R3 — Rust proof rules

WP and Hoare-style rules over the LLBC semantics, proved sound in Lean, with proof terms built by the M3 machinery.

- cites:: [[decisions#Rust semantics as an LF signature on LLBC]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Two layers in ELPI over the LHL kernel]] {intent: usesConclusionsFrom}
- cites:: [[decisions#The Rust WP is a Lean inductive proved sound]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Wp premises are the exported relations]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Rust certificates have the shape of LHL Annots]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Symbolic states have a concrete shape]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Generated preconditions carry the argument types]] {intent: usesConclusionsFrom}
- cites:: [[decisions#A slice's type bounds its length]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-23-r3-rust-proof-rules/`, Track B. Status: archived, 2026-12-23. `lh_rs_wp` proves `incr`, `get_or_zero`, `mid`, `get`, `sum_slice` and `max_index` against their contracts, with no axiom beyond `[propext, Classical.choice, Quot.sound]`; the two loops take one invariant each. `push2`, whose `&mut Vec` has symbolic contents, is still proved by `inv_tac` only. See [[rust-proof]].

## R4 — std contracts and case studies

A reviewed library of assumed contracts for the std API, conformance-tested against real std, and two or three real safe crates verified end to end.

- cites:: [[decisions#Safe Rust with std as contract hypotheses]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Rust scope is real crates]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Contracts are data over trace events]] {intent: usesConclusionsFrom}
- cites:: [[decisions#std conformance by recorded events]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Case studies are adler2 and adler32]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Integer constants are translated to their literal]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-23-r4-std-contracts/`, Track B. Status: archived, 2026-12-23. 19 contracts pass 20,203 events of the real `std`, natively and under Miri, which is not a proof that they are right. The agent reviewed them and fixed two; no person has. 8 of 14 public functions of `adler32` and `adler2` are proved; the main loops are not. `std` functions on `&` wait: [[decisions#Contracts for functions on shared references wait]]. See [[rust-std]].

## R1d — Values behind shared call arguments

An opaque call's event shows the value behind a `&` argument, so that contracts for `Vec::is_empty`, `Option::is_some` and the like can be written.

- cites:: [[decisions#Event arguments show the value behind a shared borrow]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Safe Rust with std as contract hypotheses]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/archive/2026-12-23-r1d-shared-call-args/`, Track B. Status: archived, 2026-12-23. The owner approved the edit of the trusted signature. Six new contracts, 25 in all, pass 21,404 events of the real `std`, natively and under Miri, which is not a proof that they are right; no person has reviewed them. Functions that return a borrow still have no contract. See [[rust-std]].

## P1 — Paper

Paper P1, finished against its published plan: a LaTeX source whose every measured number is read from `bench/results/*.json`, so a draft prints pending markers and a final build refuses them.

- cites:: [[decisions#Two tracks and two papers]] {intent: usesConclusionsFrom}
- cites:: [[decisions#P1 evaluates both without and with an LLM]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/p1-paper/`, Track A. Status: proposed; results-pending draft published 2026-12-16 as a Zenodo preprint (version `draft-2026-12-16`, CC BY 4.0, DOI 10.5281/zenodo.25303799; all versions 10.5281/zenodo.25303798). Versions with results are uploaded to the same record after M5. Revised 2026-12-16 after an editor review: premise corrected against LHL's Fig. 9 (assertions are already metavariables in LHL's Hoare proofs), the "only invariants and contracts" claim restated as an aim with failures counted by cause, vcgen as the main baseline, falsifiable hypotheses ([[decisions-proposed#P1 plan revised after the editor review]]).

Results filled on 2026-12-24 by `bench/p1_measure.py` (`bench/results/P1.json`): 19 of 61 tasks proved; H1 (0.28, not ≤ 0.25) and H3 (exponential on `chain n`) contradicted, H2 partly supported, H4 not run. The plan claimed that no proof-layer result existed when it was fixed; M2 and M3 results did, and the paper now says so. Zenodo still has the pending draft.

## Spec rigor review

Fixes from the 2026-12-16 architecture review (`openspec/reviews/2026-12-16-all.md`), folded into the owning changes M0–M6 and R1–R4 rather than kept as a change of their own.

- cites:: [[decisions#Unanswered opaque calls are environment outcomes]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Certificates hold no cuts]] {intent: usesConclusionsFrom}

The review report (`openspec/reviews/2026-12-16-all.md`) and its re-run (`2026-12-16-all-rerun.md`) hold the findings and their status. Status: applied to the proposed changes, 2026-12-16; re-run found one Major (R3 soundness needed `TraceOk`), fixed.

## P2 — Paper

Draft of paper P2, on safe Rust as an LF signature: one semantics that ELPI runs, that Lean receives as an export, and that proofs are stated over.

- cites:: [[decisions#Two tracks and two papers]] {intent: usesConclusionsFrom}
- cites:: [[decisions#Rust semantics as an LF signature on LLBC]] {intent: usesConclusionsFrom}

OpenSpec change `openspec/changes/p2-paper/`, Track B. Status: draft of 2026-12-24, not reviewed by the owner and not published. Numbers come from `bench/results/` or are counted from the sources (`paper/p2/scripts/results.py`). The draft says that the main loops of `adler32` and `adler2` are not verified and that no person has reviewed the `std` contracts.
