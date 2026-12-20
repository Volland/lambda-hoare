## Context

Track B's trusted base is the Lean file that lean-elpi exports from an LF signature ([[constraints#Rust semantics is the exported signature]]). Spike S6 shows that a fragment survives `lf_signature` → `lf_export` → `lf_certify`. R1 writes the whole safe-LLBC signature that R2's translator targets and R3's proof rules are proved sound against.

Two references fix the content:

- **Charon's LLBC**, the input. Names below come from Charon `main` @ `a6031c2` (2026-12-15; release tag `nightly-2026.12.15`). The relevant files are `charon/src/ast/bodies/structured.rs`, `bodies.rs`, `expressions.rs`, `places.rs` and `values.rs`. Charon's AST changes between versions: older releases had `RawStatement`, `Switch::{If, SwitchInt, Match}` and `Operand::{Copy, Move, Const}` with no trait reference. **Spike S5 pins the version, and every constructor name below must be confirmed against that pin.** The table under Decisions lists the names this design relies on.
- **Aeneas's formal LLBC**: values carry loans and borrows in place of a heap, and a `&mut` borrow moves the value out and leaves a loan behind. This is the semantics of Ho and Protzenko (ICFP 2022), which the symbolic-semantics paper (Ho, Fromherz and Protzenko, ICFP 2024) proves sound.

lean-elpi v0.4.6 facts this design depends on, read from the lean-elpi sources:

- Signatures with binders export as scope-indexed families with explicit contexts (decision *Well-scoped export with explicit contexts*, `examples/lf/StlcExport.lean`).
- Family names are capitalised and constants keep their names (`of_lam` becomes `Stlc.Of.of_lam`).
- Premises of `a <- b <- c` become Lean arguments in reverse (`c → b → a`), and implicit arguments come in first-occurrence order.
- Numerals need `#bridge nat = Nat.`. Bridged functions are `Nat`-valued only (`Elpi/LF/ProofTerm.lean:94`, `BridgeFn.fn : Array Nat → Nat`), and a negative numeral is refused (`Elpi/LF/Export.lean:223`).
- `#mode`, `#block`/`#worlds` and `#total` exist (HANDOVER §5.2 still says they do not) (`Elpi/LF/Mode.lean`, `Elpi/LF/Total.lean`), and `#total` emits a theorem only together with a kernel-checked proof.
- `#given fam = LeanFn.` binds a family to a Lean function. Its leaves are supplied by the caller.

## Goals / Non-Goals

**Goals:**

- One LF constant per semantic rule, named after the LLBC construct, and a mirror check over Charon's constructor list.
- An export that the kernel accepts with no axioms, small enough to review: a target of 1,500 lines or fewer.
- A deterministic interpreter (the same clauses under `#mode`) that agrees with `rustc` and Miri.
- Faults for every panic Charon makes explicit, and a fault for every stuck state.

**Non-Goals:**

- Translating Charon JSON (R2). Proof rules (R3). `std` contracts (R4).
- `unsafe`, a UB memory model, floats, trait objects and concurrency.
- Proving the signature adequate to MiniRust. The signature is tested against `rustc` and Miri, not proved.

## Decisions

### D-R1.1 Locals and loans are numbered; binders are kept for symbolic values (new)

**Choice:** a place starts at `p_local N`, where `N` is Charon's `LocalId`. Loan identifiers are numbers drawn from a counter in the state. The signature has no HOAS binders.

**Rejected:**

- HOAS binders for locals (`fn_body : (loc -> body) -> body`). LLBC declares all locals up front and reuses them across `StorageLive`/`StorageDead`, so a binder gives no scoping. Lookup over variable keys would also need disequality, which LF cannot state.
- `pi`-bound loan ids. Fresh names would put the remaining execution under a binder at every borrow.

**Reasons:** Charon's LLBC has no `let` and no closures with captures (closures become structs with trait impls), and its match arms project fields through places instead of binding them. The binders that [[decisions#Rust semantics as an LF signature on LLBC]] expects (`let`, arms, closures) do not occur at the LLBC level. Binders do pay off in R3, where symbolic values are `pi` eigenvariables.

This **amends** that decision. Edges: `motivated_by:: [[decisions#Charon front end with an ELPI translator]]` and `motivated_by:: [[constraints#Rust semantics is the exported signature]]` (a smaller export is easier to review).

### D-R1.2 Machine integers are fixed-width bit strings (amended 2026-12-17)

**Choice:** `v_int : ity -> bits -> val`, where `bits` is `bnil` or `bc K B` with `K` a bit `k0`/`k1`, little-endian, exactly the type's width long. Add, subtract, multiply, divide, shift, bitwise operations and comparisons are LF rules over those bits. Overflow is a carry (unsigned) or a sign test (signed), and equality is structural. Identifiers are unary numerals `z`, `s N`.

**Amended** (owner's decision): the design bridged `nat` to Lean's `Nat`. lean-elpi 0.4.6 cannot export a bridged type inside a value constructor (`synOrder` does not count bridged families, and the emitted constructor mentions an unknown `Bt.Nat` and `sorry`). See [[decisions#Machine integers are fixed-width bit strings]].

**Rejected:** bridged `Nat` (not exportable here); an LF `int` with `pos`/`negsucc`; `#given` relations in a hand-written `Prim.lean`.

### D-R1.3 Stuck states are faults (new)

**Choice:** a fault `f_stuck` is the outcome of:

- reading `v_bot`, or accessing a `v_mloan` whose loan no live borrow carries (a loan that can be ended is ended first, by `end_loan`);
- writing through an ended borrow;
- a projection whose shape does not fit the value;
- a call to an unknown function;
- a `Break n` or `Continue n` deeper than the enclosing loops.

The fault has explicit rules, written as complements over value shapes and backed by totality theorems for the `read_place`, `write_place`, `eval_operand` and `eval_rvalue` families (`#total` where its coverage checker accepts the family, a hand proof in `Totality.lean` where a bridged arithmetic premise hides the case split).

Totality of the expression families does not cover `exec` itself, whose loops make it partial. `exec_deterministic` and a fuel-indexed `exec?` proved sound, and total on loop-free code, close that gap (review finding M-3). These proofs, and the totality theorems, moved to `r1b-llbc-metatheory` (owner, 2026-12-17).

**Rejected:** leaving such states with no derivation, as LHL does for `assume false`. `Safe := ∀ o, Exec … o → …` would then hold vacuously for any image that a translator bug makes stuck.

**Reasons:** a theorem about a wrong image must fail, not pass. Edge: `motivated_by:: [[glossary#Panic freedom]]`.

### D-R1.4 Calls without a body read an external trace (new)

**Choice:**

- The state is `st Frames NextLoan Trace`.
- A call to a function the table marks `opaque` consumes the head event `ev F Args Ret Outs` of `Trace`. That event gives the return value (or `r_panic`) and the new values behind each `&mut` argument.
- An empty trace, or a head that names another function or other arguments, gives the outcome `o_env` (rule `call_opaque_env`): the environment did not answer this call. `Safe` admits `o_env`. Like `o_fault`, `o_env` ends the block or loop that contains it.
- Theorems quantify over every trace whose events satisfy the assumed contracts (R4): `∀ tr, TraceOk contracts tr → Safe …`.

Why `o_env` and not `f_stuck` (review finding C-1): `TraceOk` constrains only events of contracted functions, so it admits traces whose head names another function. If such a head were `f_stuck`, every `FnHolds` for a function with an opaque call would be false. Non-vacuity is kept because the quantified traces always include one that answers each call; for a call outside the contract's `pre`, or to a function with no contract, that answer may be `r_panic`, which breaks `Safe`.

**Rejected:**

- An empty LF family for opaque calls: every opaque call would have no derivation, making `Safe` vacuous.
- A `#given` family bound to a fixed Lean definition: that is an axiom-like fixed meaning, not a hypothesis.
- Havoc without a trace: hypotheses could then not mention it.

**Reasons:** assumed contracts stay hypotheses in the statement ([[decisions#Safe Rust with std as contract hypotheses]]). The signature stays first-order. Conformance can record real `std` traces and check contracts on them (R4).

Edge: `motivated_by:: [[glossary#Assumed contract]]`.

A short list of core functions whose meaning is structural are not opaque. These are `core::slice::<impl [T]>::len`, `alloc::boxed::Box::new` and `core::num::<impl uN/iN>::wrapping_{add,sub,mul}`, whichever of them Charon leaves as calls (S5 says which). They get `builtin_*` rules in the signature, so trivial code needs no trace.

### D-R1.5 A hand-written statement file joins the trust base (new)

**Choice:** `rust/LambdaHoareRust/Statement.lean` (target: 120 lines or fewer, reviewed) defines:

- `Contract` (`pre : List Val → Prop`, and `post : List Val → Val → List Val → Prop` over arguments, result and final values behind `&mut` arguments);
- `Safe F s st (Q : Outcome → Prop) := ∀ o, Exec F s st o → o = .o_env ∨ (Q o ∧ ∀ f, o ≠ .o_fault f)`, one form over outcomes, so returns (`o_ret`), loop exits and normal completion are all judged by `Q`;
- `EntryState`, `ExtContract`, `ExtContracts := List (Nat × ExtContract)` (keyed by the function id in trace events), `TraceOk ext tr` and `FnHolds ext prog f spec` (for every trace with `TraceOk ext`, every entry the precondition admits is `Safe` for the `Q` that relates `o_ret` to `spec.post`). The table `ext` of assumed contracts therefore appears in every statement.

**Rejected:** generating them from LF. `Safe` quantifies over all outcomes and is not an inductive judgment, so `lf_export` cannot produce it.

**Reasons:** LHL's trusted `Core.lean` holds `Safe`, `Holds` and `ProcHolds` next to `BigStep` for the same reason (`LHL/Core.lean:587`, `:609`, `:632`). This **amends** [[constraints#Rust semantics is the exported signature]]: the trust base becomes the export plus `Statement.lean`.

### D-R1.6 Conformance runs in the debug profile (new constraint)

**Choice:** examples are built with `overflow-checks = true` (the `dev` profile, or `[profile.release] overflow-checks = true`). Only then does MIR carry `BinOp::Add(OverflowMode::Panic)` and the `Assert { check_kind: Overflow … }` that the signature gives a fault.

Constraint: `constrains::` the conformance requirement. Source: rustc's `-C overflow-checks`.

### LLBC constructors the signature covers (confirm in S5)

| Charon (`a6031c2`) | LF constant(s) | LHL analogue |
|---|---|---|
| `StatementKind::Assign` (`structured.rs:54`) | `exec_assign`, `exec_assign_fault` | `BigStep.lassign_ok`/`_err` (`Core.lean:433`, `:436`) |
| `StorageLive`, `StorageDead`, `Nop`, `PlaceMention` | `exec_storage_live`, `exec_storage_dead`, `exec_nop`, `exec_mention` | `BigStep.skip` (`:431`) |
| `Drop` (drop glue of types without a user `Drop` impl), `DropEmptyBox` | `exec_drop` (ends loans inside, writes `v_bot`) | none |
| `Assert { assert: Assert { cond, expected, check_kind, call }, on_failure: AbortKind::Panic, on_unwind }` | `exec_assert_ok`, `exec_assert_panic` | `BigStep.assert_ok`/`assert_false` (`:468`, `:471`) |
| `Call { call: Call { func: FnOperand::Regular, args, safety }, dest, on_unwind }` | `exec_call`, `exec_call_opaque` | `BigStep.lcall_ok` (`:521`) |
| `Switch { data: SwitchData { scrutinee: SwitchScrutinee::{Value, Discriminant}, branches, fallback }, branches }` | `exec_switch_hit`, `exec_switch_fallback` | `BigStep.ite_true`/`ite_false` (`:546`, `:550`) |
| `Loop`, `Break(n)`, `Continue(n)` | `exec_loop_*`, `exec_break`, `exec_continue` | `BigStep.while_*` (`:554`–`:569`) |
| `Panic` (only with `--reconstruct-panic-calls`), `Return`, `UndefinedBehavior` | `exec_panic`, `exec_return`, `exec_ub` (`f_stuck`) | `BigStep.ret` (`:483`) |
| `Operand::{Copy, Read, Move, Const}` | `eval_copy`, `eval_read`, `eval_move`, `eval_const` | `evalExpr` (`Core.lean:320`) |
| `Rvalue::{Use, Ref, BinaryOp, UnaryOp, Discriminant, Aggregate, Repeat}` | `rv_*` | `evalExpr` |
| `BorrowKind::{Shared, Mut, TwoPhaseMut, Shallow, UniqueImmutable}` | `borrow_shared`, `borrow_mut` (`TwoPhaseMut` as `Mut`; `Shallow` and `UniqueImmutable` as `Shared`) | none |
| `BinOp::{Add, Sub, Mul, Div, Rem, Shl, Shr}(OverflowMode::{Panic, Wrap, UB})`, `BitXor`, `BitAnd`, `BitOr`, `Eq`, `Lt`, `Le`, `Ne`, `Ge`, `Gt`, `Cmp` | `binop_*` | `IntBinOp.apply`, `BvBinOp.apply` (`:121`, `:153`) |
| `UnOp::{Not, Neg, Cast(CastKind::Scalar)}` | `unop_*` | `BvUnOp.apply` (`:145`) |
| `PlaceKind::{Local, Projection}`, `ProjectionElem::{Deref, Field, Index, PtrMetadata}` | `p_local`, `p_deref`, `p_field`, `p_index`, `p_meta` | `store_ok`/`store_oob` (`:445`, `:452`) |
| `AggregateKind::{Adt, Array}` | `agg_adt`, `agg_array` | none |
| `BuiltinAssertKind::{BoundsCheck, Overflow, OverflowNeg, DivisionByZero, RemainderByZero}` | fault payloads `fk_bounds`, `fk_overflow`, `fk_neg_overflow`, `fk_div_zero`, `fk_rem_zero` | `Fault.*` (`Core.lean:68`) |

Outside R1, each refused with a named error by R2: `InlineAsm`, `UnwindTerminate`, `UnwindResume`, `SetDiscriminant`, `Borrowck`, `FnOperand::Dynamic`, `Rvalue::RawPtr`, `NullaryOp`, `AggregateKind::RawPtr`, `UnOp::VTableLookup`, `ProjectionElem::{Subslice, Offset}`, `PlaceKind::Global` (except constants), every `CastKind` other than `Scalar`, `AbortKind::{UndefinedBehavior, UnwindTerminate}` as an assert's `on_failure`, and `BuiltinAssertKind::{MisalignedPointerDereference, NullPointerDereference, NullReferenceCreated, InvalidEnumConstruction, ResumedAfterReturn, ResumedAfterPanic, ResumedAfterDrop}`. `on_unwind` blocks are not executed: a panic is a fault outcome, not an unwind. Checked against `a6031c2` on 2026-12-17 (task 1.2).

### Signature sketch

```
#lf
#bridge nat = Nat.
#bridge add : nat -> nat -> nat = Nat.add.        % likewise sub mul div mod pow land lor xor shl shr
ity : type.  i8 : ity. … u128 : ity. usize : ity. isize : ity.
val : type.  vals : type.  nats : type.
v_bot : val.  v_bool_t : val.  v_bool_f : val.  v_int : ity -> nat -> val.
v_adt : nat -> vals -> val.  v_array : vals -> val.  v_box : val -> val.
v_mloan : nat -> val.  v_sloan : nats -> val -> val.  v_mborrow : nat -> val -> val.  v_sborrow : nat -> val.
st : type.  st_mk : frames -> nat -> trace -> st.
outcome : type.  o_ok : st -> outcome.  o_ret : st -> outcome.  o_break : nat -> st -> outcome.
o_continue : nat -> st -> outcome.  o_fault : fault -> outcome.  o_env : outcome.
exec : fntable -> stmt -> st -> outcome -> type.
#mode exec +F +S +St -O.
vals_len : vals -> nat -> type.  vals_nth : vals -> nat -> val -> type.   % spec vocabulary used by R2's contracts
```

### Representative clause and the Lean it exports

The rule for `StatementKind::Assign` (Charon `structured.rs:54`) mirrors `BigStep.lassign_ok` (`LHL/Core.lean:433`):

```
% exec_assign — StatementKind::Assign (charon structured.rs:54); mirrors BigStep.lassign_ok (LHL/Core.lean:433)
exec_assign : exec F (s_assign P R) S (o_ok S2)
  <- eval_rvalue F R S S1 (r_val V)
  <- write_place P V S1 S2.
```

`lf_export llbc` emits (premises reversed, implicit arguments in first-occurrence order; S6 confirms the exact shape):

```lean
inductive Exec : FnTable → Stmt → St → Outcome → Prop where
  | exec_assign {F : FnTable} {P : Place} {R : Rvalue} {S S2 S1 : St} {V : Val} :
      WritePlace P V S1 S2 → EvalRvalue F R S S1 (RRes.r_val V) →
      Exec F (Stmt.s_assign P R) S (Outcome.o_ok S2)
```

For the concrete run of `fn incr(x: &mut u32) { *x += 1; }` from a state where local 1 holds `v_mborrow 0 (v_int u32 41)`, `lf_certify` yields a theorem whose proof is `@LambdaHoare.Rust.Llbc.Exec.exec_assign …` applied to a `WritePlace.wp_deref_mut …` derivation. The bridged `Nat.add 41 1` and the comparison `Nat.sub (Nat.add 42 1) (Nat.pow 2 32) = 0` are closed by the kernel's unfolding.

### Sides

- **ELPI computes:** runs (`#lh_rs_run`) and certificate search (`lf_certify`).
- **Lean elaborates:** the export and `Statement.lean`.
- **The kernel checks:** constructor applications of `Exec`, plus bridged `Nat` arithmetic by unfolding.
- **Untrusted:** the interpreter, the conformance harness and `scripts/check-rs-mirror.py`.

```mermaid
flowchart LR
  SIG["rust/elpi/lh_rs_sig.elpi<br/>#lf signature (trusted source)"] -->|lf_export llbc| LLBC["rust/LambdaHoareRust/Llbc.lean<br/>exported, committed, reviewed"]
  STMT["Statement.lean<br/>Safe · Contract · FnHolds (reviewed)"] --> LLBC
  SIG -->|same clauses, #mode| RUN["#lh_rs_run<br/>ELPI interpreter"]
  RUN -->|lf_certify| CERT["theorem : Exec F s st o<br/>kernel-checked"]
  CERT --> LLBC
  RUSTC["rustc debug build"] --> CMP{{"conformance<br/>reference wins"}}
  MIRI["cargo miri test"] --> CMP
  RUN --> CMP
```

### Agent-facing design

- **An agent writes:** nothing in R1's trusted files. A human reviews every change to `lh_rs_sig.elpi`, `Llbc.lean` and `Statement.lean`. Agents may add conformance examples and regression tests.
- **Mechanical:** export, mirror check, interpreter and certification.
- **Structured errors:** `#lh_rs_run` and the conformance harness report `{rule, construct, charon_ctor, state_excerpt, fuel, doc}`. For example: `stuck: read_place p_deref on v_bot (rule read_deref_bot, Charon ProjectionElem::Deref) — see rust/docs/semantics.md#stuck`.
- **File size:** each Lean file checks alone with `lake env lean` in seconds. The export is split per family group if it passes 1,500 lines.

## Risks / Trade-offs

- **Export too large or slow to elaborate.** Mitigation: measure in S6 and here, split families, and keep values first-order.
- **Charon constructor churn.** Mitigation: pin in S5; every clause names its constructor; `scripts/check-rs-mirror.py` diffs against Charon's `generate-asts` output.
- **Bit-pattern arithmetic makes signed specs awkward.** Mitigation: R2 prints signed values through `Int.bmod`, with lemmas in R3.
- **Loan bookkeeping makes `end_loan` nondeterministic.** Mitigation: a deterministic order (innermost frame first, left to right), stated as a mode-correct relation and tested by conformance.
- **`Statement.lean` is trusted, hand-written code.** Mitigation: 120 lines or fewer, review, and `#guard_msgs` on its `#print` output.
- **Miri and debug `rustc` differ** on UB that safe code cannot reach. Mitigation: a disagreement that is not a panic or a return value is reported, not compared.

**Measurements** go to `bench/results/R1.json`:

- export lines, families and constructors;
- elaboration time of `Llbc.lean`;
- per certified run: proof-term size and kernel check time;
- interpreter steps per second;
- conformance inputs, agreements and disagreements per example;
- `#total` results.

## Spike outcomes (M0)

S6 confirmed the LF route ([[decisions#LLBC semantics as an environment-style LF signature]]) and set these limits on the signature:

- A premise that instantiates a binder (`eval (F V) R`) is outside the exportable fragment. Any binder (none at the LLBC level, per D-R1.1; R3's symbolic values) is evaluated environment-style: `pi x\ binds x V -> eval … (F x) …`.
- Binder positions are written as λs in every clause (`let E (x\ F x)`), and a binder's domain is its own syntax family.
- Do not name LF families `nat` or `lookup`: the export emits its own `Nat`-indexed contexts and `Lookup`, and the generated code then fails to elaborate.
- Inversion over the export is slow (6.4 s for a five-line program by blind `cases`): R1's own meta-theorems must not rely on blind inversion; measure inversion per feature.
- The S6 fragment exports to 19 families and 87 constructors in 0.2 s (`bench/results/S6.json`); grow it one feature at a time.

## As built (2026-12-17)

The signature `rust/elpi/lh_rs_sig.elpi` departs from the sketches above in these points; the owner reviews them with the trusted files.

- **Names.** The signature is loaded as `LambdaHoare.Rust.Llbc`, so the export and `lf_certify` certificates share that namespace; the export has no wrapper namespace.
- **No `#mode`.** lean-elpi checks `#mode` against premises in reverse search order; premises are written in search order and `#mode` is left out ([[decisions#LF premises are written in search order]]). The interpreter runs the same clauses by depth-first search.
- **Syntax roots.** A family becomes syntax only if another family takes it as an index. `trace`, `event`, `bk` and `fault` are used only inside constructors, so the rule-less judgment `syntax_roots` indexes them.
- **Export split.** `exportSource` emits one mutual block of 218 judgments, which Lean did not elaborate in 10 minutes. `scripts/split_mutual.py` regroups it into strongly connected components: 1,378 lines, about 2 s.
- **Faults.** `fault` is `f_stuck` or `f_panic K`. `K` is a `faultKind`: `fk_bounds`, `fk_overflow`, `fk_neg_overflow`, `fk_div_zero`, `fk_rem_zero`, or `fk_explicit` for `Panic` and panicking trace answers.
- **Trace.** `trace` is `tr_nil` or `tr_cons (ev G Args Ret Outs) Tr`, with `Ret` being `r_val V` or `r_panic`. A call matches the head event by total value-equality judgments, or else ends in `o_env` (rule `call_opaque_env`). Only top-level `&mut` arguments receive `Outs`.
- **Builtins.** `bi_len`, `bi_box_new`, `bi_wadd`/`bi_wsub`/`bi_wmul`, and `bi_addo`/`bi_subo`/`bi_mulo`, the `*_with_overflow` intrinsics that S5 shows Charon emitting before an `Assert`.
- **Excluded.** `BinOp::Cmp` (an `Ordering` result) is excluded. A discriminant is the variant's index; explicit discriminants are out of scope. `rust/elpi/mirror.json` lists what is out and why.
