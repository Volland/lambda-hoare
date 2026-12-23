## Why

R1 and R2 give a trusted semantics and images of real functions, but no way to prove anything about them except by induction on `Exec` by hand. R3 brings Track A's thesis to Rust. A WP judgment over LLBC is proved sound in Lean against the exported `Exec`. ELPI then builds its proof terms with the M3 proof-layer machinery: intermediate assertions by higher-order pattern unification, and loop invariants and contracts from a certificate. The result is `LambdaHoare.Rust.FnHolds ext …` for a Rust function, where the table `ext` of assumed `std` contracts is part of the statement.

Track B, milestone **R3**. Depends on `r2-rust-translator` (images and contracts) and on `m3-proof-layer` (shared ELPI proof machinery, candidate backtracking, residual-goal tactics). It relies on spike S6 (an LF export that Lean proofs can use) and S3 (kernel cost of `rfl` evaluation facts). Trust base touched: none. The rules, their soundness proofs, the evaluators and the ELPI clauses are untrusted; every theorem is about `Statement.lean` and the export.

## What Changes

- Premises over the exported relations, inverted symbolically by `rs_inv` (over R1b's `inv_tac`), with forward facts for bit arithmetic (`Proof/Arith.lean`, `Div.lean`) closed by `rs_arith`. (Amended 2026-12-21: functional evaluators were the original plan.)
- `rust/LambdaHoareRust/Proof/Wp.lean`: `inductive Wp (F) (Γ : Contracts) (ext : ExtContracts) : Llbc.Stmt → (Llbc.Outcome → Prop) → Llbc.St → Prop` and `WpBlock`, one rule per LLBC statement form. They mirror LHL's `WpD`: `cons` takes `M` as `WpD.seq` does (`LHL/WP/WP.lean:127`), `loop` takes an invariant as `WpD.whileDo` does (`:142`), and `call` goes by contract as `WpD.call` does (`:151`). An `opaque` rule uses the assumed contract `ext` gives the callee.
- Soundness: `Wp.sound`, `WpBlock.sound` and `fnProvable_holds : FnProvable ext … → FnHolds ext …`.
- Certificates: `LambdaHoare.Rust.Cert.RsAnnots := List (Nat × FnAnn)`. `FnAnn` has `spec` and `invs` (no cuts, as in Track A), mirroring `LHL.Vcgen.ProcAnn`/`Annots` (`LHL/Vcgen/Vcgen.lean:224`, `:232`). Loops are numbered in pre-order, and candidate lists are tried by backtracking.
- `rust/elpi/lh_rs_proof.elpi`: one clause per `Wp`/`WpCases` constructor, answering a plan that `lh_rs_wp` runs in Lean; each `Wp.seq` assertion is found by Lean's higher-order pattern unification. (Amended 2026-12-21: ELPI emitting `{{ }}` terms with `pi` eigenvariables was the original plan.)
- Tactic `lh_rs_wp cert := c`, which proves `FnHolds ext prog f spec`, with `ext` the assumed contracts. Structured errors name the rule, goal, certificate entry and doc anchor.
- Case examples: `sum_slice`, `get`, `get_or_zero`, `incr`, `max_index` and `mid`, all proved and axiom-clean.

## Capabilities

### New Capabilities
- `rs-proof`: WP rules over LLBC with soundness, Rust certificates, the ELPI proof builder and the `lh_rs_wp` tactic.

## Decisions

- [[decisions#Rust semantics as an LF signature on LLBC]]
- [[decisions#Two layers in ELPI over the LHL kernel]]
- [[decisions#Certificates are LHL Annots in Lean files]]
- [[decisions#Safe Rust with std as contract hypotheses]]
- [[constraints#Rust semantics is the exported signature]]

design.md proposes four decisions: a WP judgment proved sound rather than exported, premises over the exported relations inverted symbolically, a Rust certificate type shaped like `Annots`, and symbolic values as free variables in shape-concrete states, with ELPI planning the proof (the second and fourth amended on 2026-12-21).

## Impact

- tg.md: `changes#R3 — Rust proof rules`, `glossary#Intermediate assertion`, `glossary#Certificate` (Track B analogue), `decisions#Certificates are LHL Annots in Lean files`.
- Requirements added: [[openspec:rs-proof#WP rules over LLBC]], [[openspec:rs-proof#Soundness against the export]], [[openspec:rs-proof#Relational premises inverted symbolically]], [[openspec:rs-proof#Rust certificates]], [[openspec:rs-proof#Proof plans built in ELPI]], [[openspec:rs-proof#lh_rs_wp tactic]], [[openspec:rs-proof#Certificate search]].
- Code: `rust/LambdaHoareRust/Proof/`, `rust/LambdaHoareRust/Cert.lean`, `rust/elpi/lh_rs_proof.elpi`, `rust/certs/`, `rust/tests/Proof/`.

## Out of scope

Termination (partial correctness, as LHL's `WpD`), VCGen and Hoare-style methods for Rust, region abstractions and symbolic borrow joins at loop heads (loops that carry a reborrowed `&mut` cursor from one iteration to the next are deferred), `std` contracts (R4), and concurrency.
