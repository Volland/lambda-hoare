---
type: Concept
openspec: [rs-semantics, rs-conformance]
---
# Rust semantics

The Track B semantics: safe Rust at Charon's LLBC level as an LF signature, exported to Lean as the trusted base, run by an interpreter and tested against rustc and Miri.

## Signature and export

`rust/elpi/lh_rs_sig.elpi` gives one clause per rule, each headed with the Charon constructor it mirrors. `scripts/export-llbc.py` writes the trusted `rust/LambdaHoareRust/Llbc.lean`.

- defines:: [[openspec:rs-semantics#LLBC LF signature]]
- defines:: [[openspec:rs-semantics#Exported Lean semantics]]

The export's mutual block is split into strongly connected components so that Lean elaborates it in about 2 s. `scripts/check-rs-mirror.py` checks `rust/elpi/mirror.json` against a snapshot of the pinned Charon enums. The route is [[decisions#Rust semantics as an LF signature on LLBC]].

## Values, loans and faults

Values are Aeneas-style: loans and borrows sit in place, and machine integers are fixed-width little-endian bit strings with arithmetic as LF rules.

The decisions behind them: [[decisions#Machine integers are fixed-width bit strings]], [[decisions#Stuck states are faults]], [[decisions#Locals and loans are numbered]].

A run ends in a value, a panic of a given kind, `f_stuck` (a state the rules do not accept, such as reading a moved value) or `o_env` (an opaque call the trace did not answer). `rust/docs/semantics.md` explains each one and its rule.

## Trace and statement

Calls to functions without a body read an argument-carrying trace. `Statement.lean` defines `Safe`, `TraceOk` and `FnHolds` over the export, with assumed contracts as hypotheses.

The decisions behind them: [[decisions#Calls without a body read an external trace]], [[decisions#A hand-written statement file joins the trust base]].

- defines:: [[openspec:rs-semantics#Statement file]]

## Interpreter and conformance

`#lh_rs_run` runs an image by ELPI search over the same clauses. `lf_certify` turns a run into a kernel-checked `Exec` or `Fncall` term. `rust/tests/conformance/run.py` compares outcomes with rustc and Miri.

- defines:: [[openspec:rs-conformance#Interpreter over the signature]]
- defines:: [[openspec:rs-conformance#Certified runs]]
- defines:: [[openspec:rs-conformance#Differential conformance against rustc and Miri]]

Agreement on the drawn inputs is not a proof of adequacy. A theorem is about the program under this semantics.

## Metatheory

Every judgment reachable from `exec` has a uniqueness theorem in the generated `Det.lean`, which gives `exec_deterministic`. The generated `ExecFn.lean` is a proof-carrying interpreter behind `exec?` and `exec?_sound`.

- defines:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]
- defines:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds]]

The decisions: [[decisions#Uniqueness by recursors and a mode analysis]], [[decisions#exec? is a generated proof-carrying interpreter]], [[decisions#push2's specification is over Vec<u32>]]. `inv_tac` (`DetTac.lean`) inverts a call over symbolic data, as in `push2_holds`. Totality is R1c's.
