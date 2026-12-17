## Why

**This change adds trusted code.** It writes the Track B trusted base: the LF signature of safe LLBC in `rust/elpi/lh_rs_sig.elpi`, the Lean file `rust/LambdaHoareRust/Llbc.lean` that lean-elpi exports from it, and a short hand-written statement file (`Safe`, `FnHolds`, `Contract`) that LF cannot express. Both Lean files are committed and reviewed like LHL's `Core.lean`.

LHL has no heap, references or data types, so real safe-Rust crates need their own semantics. R1 grows spike S6's fragment to the safe LLBC that Charon emits, following Aeneas's formal LLBC: values with loans and borrows, places, `Box`, ADTs, `match`, loops, calls, and panics as faults. It adds an ELPI interpreter (the same clauses, run as a search) and conformance tests against `rustc` and Miri.

Track B, milestone **R1**. Depends on `m0-spikes` (S5 for the Charon constructor set, S6 for the LF route). If S6 fails, the semantics in this change is written by hand as a Lean deep embedding, as [[decisions#Rust semantics as an LF signature on LLBC]] says. Trust base touched: **Track B, the exported LLBC signature** (created here).

## What Changes

- `rust/elpi/lh_rs_sig.elpi` (`#lf`): syntax families for integer types, values, places, operands, rvalues, statements, blocks, function tables and states. Judgment families `eval_operand`, `eval_rvalue`, `read_place`, `write_place`, `end_loan`, `exec`, `exec_block`, `exec_loop` and `call`. One LF constant per rule, each naming its Charon constructor.
- Machine integers are bit patterns in Lean `Nat`. The signature computes on them with `#bridge` to core `Nat` functions, so the kernel checks arithmetic by unfolding, with no new definitions.
- Faults are outcomes: `f_panic` with Charon's `BuiltinAssertKind` (`Overflow`, `BoundsCheck`, `DivisionByZero`, `RemainderByZero`, `OverflowNeg`), explicit `Panic`, and `f_stuck` for any state outside the borrow protocol. A stuck image therefore cannot be proved safe.
- Calls to functions with no body (`std`, opaque items) read the next event of an external trace held in the state. Assumed contracts constrain that trace in theorem statements (R4).
- `lf_export` produces `LambdaHoare.Rust.Llbc` in `rust/LambdaHoareRust/Llbc.lean`. `rust/LambdaHoareRust/Statement.lean` defines `Safe`, `Contract` and `FnHolds` over it.
- Determinism of `exec`, a fuel-indexed `exec?` and totality of the expression families moved to `r1b-llbc-metatheory` (owner, 2026-12-17).
- `#lh_rs_run`: an ELPI interpreter over the same clauses, with fuel. `lf_certify` turns a concrete run into a kernel-checked `Exec` derivation.
- Conformance: `rust/tests/conformance/` runs each example under `rustc` (debug profile), `cargo miri test` and `#lh_rs_run` on generated inputs, and compares the results.

## Capabilities

### New Capabilities
- `rs-semantics`: the LF signature of safe LLBC, its Lean export and the statement file.
- `rs-conformance`: the interpreter and differential tests against `rustc` and Miri.

## Decisions

- [[decisions#Rust semantics as an LF signature on LLBC]]
- [[decisions#Safe Rust with std as contract hypotheses]]
- [[decisions#Rust scope is real crates]]
- [[decisions#Charon front end with an ELPI translator]]
- [[constraints#Rust semantics is the exported signature]]

design.md proposes six new decisions (D-R1.1–D-R1.6), recorded in tg.md before code.

## Impact

- tg.md: `decisions#Rust semantics as an LF signature on LLBC` (amended), `constraints#Rust semantics is the exported signature` (amended to include `Statement.lean`), `changes#R1 — LLBC semantics`, `glossary#Rust image`, `glossary#Panic freedom`.
- Requirements added: [[openspec:rs-semantics#LLBC LF signature]], [[openspec:rs-semantics#Exported Lean semantics]], [[openspec:rs-semantics#Machine integers]], [[openspec:rs-semantics#Loans and borrows]], [[openspec:rs-semantics#Panics and stuck states are faults]], [[openspec:rs-semantics#Opaque calls read a trace]], [[openspec:rs-semantics#Structural core builtins]], [[openspec:rs-semantics#Statement file]], [[openspec:rs-semantics#Totality of expression judgments]], [[openspec:rs-conformance#Interpreter over the signature]], [[openspec:rs-conformance#Certified runs]], [[openspec:rs-conformance#Differential conformance against rustc and Miri]].
- Code: `rust/elpi/lh_rs_sig.elpi`, `rust/LambdaHoareRust/`, `rust/tests/`, `scripts/check-rs-mirror.py`.

## Out of scope

`unsafe`, raw pointers, `InlineAsm`, unions, floats, trait objects (`FnOperand::Dynamic`, `VTableLookup`), `Subslice` and `Offset` projections, user `Drop` impls, generics left unmonomorphised (R2 decides), and concurrency. The Charon translator is R2, proof rules are R3, `std` contracts are R4.
