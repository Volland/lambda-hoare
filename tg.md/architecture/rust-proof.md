---
type: Concept
openspec: [rs-proof]
---
# Rust proofs

How a Rust function is proved to meet its contract: a WP judgment over the LLBC semantics, a plan from ELPI, and a Lean tactic whose term the kernel checks.

## Rules and soundness

`Wp` has a rule for each statement form that can end without a fault, over the exported relations. `Wp.sound` and `fnProvable_holds` turn a derivation into `FnHolds`.

- defines:: [[openspec:rs-proof#WP rules over LLBC]]
- defines:: [[openspec:rs-proof#Soundness against the export]]

`scripts/check-rs-mirror.py --proof` compares the rules with `exec`'s statement forms and with the planner's clauses. The reasons are in [[decisions#The Rust WP is a Lean inductive proved sound]] and [[decisions#Wp premises are the exported relations]].

## Plan and tactic

`lh_rs_wp` prints the function table for ELPI, gets the rule for each statement, applies the rules and closes their premises by symbolic inversion and arithmetic.

- defines:: [[openspec:rs-proof#Proof plans built in ELPI]]
- defines:: [[openspec:rs-proof#Relational premises inverted symbolically]]
- defines:: [[openspec:rs-proof#lh_rs_wp tactic]]

Each statement's proof becomes an auxiliary theorem, which keeps the final term small. Failures name the rule or certificate entry they come from, with an anchor in `rust/docs/proof.md`. The states' shape is [[decisions#Symbolic states have a concrete shape]].

## Certificates and search

A certificate holds one invariant per loop. With `candidates :=`, the tactic tries several certificates in order within a budget and reports where each one failed.

- defines:: [[openspec:rs-proof#Rust certificates]]
- defines:: [[openspec:rs-proof#Certificate search]]

The format is [[decisions#Rust certificates have the shape of LHL Annots]].

## Opaque calls

A call to a function without a body is answered by the trace. The tactic uses the callee's contract through `TraceOk`, and refuses to plan when `ext` has no contract for it.

- defines:: [[openspec:rs-proof#Opaque-call rule]]

A contract is a hypothesis of the theorem, never an axiom. If its postcondition admits a panic, the panic case stays open and the proof fails.
