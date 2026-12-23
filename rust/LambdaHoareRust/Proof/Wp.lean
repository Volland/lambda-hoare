import LambdaHoareRust.Statement

/-!
# A weakest-precondition judgment over LLBC (R3)

`Wp F Γ s Q st`: from `st`, every outcome of `s` in the table `F` is acceptable for `Q`: the
environment's failure `o_env`, or an outcome `Q` accepts that is not a fault (`Good`). One rule per
statement form of the signature's `exec`, mirroring LHL's `WpD` (`LHL/WP/WP.lean`): `seq` takes an
intermediate assertion `M` as `WpD.seq` does (`:127`), `loop` an invariant as `WpD.whileDo` does
(`:142`), and `call` a contract from `Γ` as `WpD.call` does (`:151`).

The premises of the leaf rules quantify over the results of the signature's own relations
(`Eval_rv`, `Write`, …): each is the inversion of its `exec` clause. A proof discharges them by
inverting those relations (`inv_tac`), on states whose payloads may be symbolic. Calls to builtins
and to opaque functions (answered by the trace) go through the relation too (`call_rel`).

Untrusted: `Wp.sound` (`WpSound.lean`) proves every rule against the exported `Exec`.
-/

namespace LambdaHoare.Rust.Proof
open LambdaHoare.Rust.Llbc

-- @tg: implements:: [[openspec:rs-proof#WP rules over LLBC]]

/-- An outcome a statement may end in under `Q`: the environment's failure, or accepted by `Q`
and not a fault. `Safe F s st Q` is `∀ o, Exec F s st o → Good Q o`. -/
def Good (Q : Outcome → Prop) (o : Outcome) : Prop :=
  o = .o_env ∨ (Q o ∧ ∀ f, o ≠ .o_fault f)

/-- What the first statement of a sequence owes: normal completion lands in `M`; any other
outcome is the sequence's own. -/
def onOk (M : St → Prop) (Q : Outcome → Prop) : Outcome → Prop
  | .o_ok τ => M τ
  | o => Q o

/-- What a loop body owes: completion and `continue 0` re-establish the invariant; `break 0`
ends the loop normally; outer breaks and continues lose one level. -/
def onLoop (I : St → Prop) (Q : Outcome → Prop) : Outcome → Prop
  | .o_ok τ => I τ
  | .o_continue .z τ => I τ
  | .o_continue (.s n) τ => Q (.o_continue n τ)
  | .o_break .z τ => Q (.o_ok τ)
  | .o_break (.s n) τ => Q (.o_break n τ)
  | o => Q o

/-- A contract for a call of a function with a body: over the argument values and the caller's
state at the call, and the call's result. -/
structure CallSpec where
  pre : Val → St → Prop
  post : Val → St → Cres → Prop

/-- The contracts of the functions a proof calls by contract. -/
abbrev Contracts := Num → Option CallSpec

/-- Every contract in `Γ` holds of the calls it admits. Each callee's own theorem gives it. -/
def Valid (F : Fntable) (Γ : Contracts) : Prop :=
  ∀ G c, Γ G = some c → ∀ As S C, c.pre As S → Fncall F G As S C → c.post As S C

mutual
/-- The weakest-precondition judgment; see the module docstring. -/
inductive Wp (F : Fntable) (Γ : Contracts) : Stmt → (Outcome → Prop) → St → Prop where
  /-- `exec_nop`. -/
  | nop {Q S} : Good Q (.o_ok S) → Wp F Γ .s_nop Q S
  /-- `exec_assign`: every result of the rvalue, assigned, is acceptable. -/
  | assign {Q S P R} : (∀ Res, Eval_rv R S Res → ∀ O, Asgk P Res O → Good Q O) →
      Wp F Γ (.s_assign P R) Q S
  /-- `exec_storage_live`. -/
  | live {Q S N} : (∀ O, Write (.pl_local N) .v_bot S O → Good Q O) → Wp F Γ (.s_live N) Q S
  /-- `exec_storage_dead`. -/
  | dead {Q S N} : (∀ O, Write (.pl_local N) .v_bot S O → Good Q O) → Wp F Γ (.s_dead N) Q S
  /-- `exec_mention`. -/
  | mention {Q S P} : Good Q (.o_ok S) → Wp F Γ (.s_mention P) Q S
  /-- `exec_drop`. -/
  | drop {Q S P} : (∀ O, Write P .v_bot S O → Good Q O) → Wp F Γ (.s_drop P) Q S
  /-- `exec_assert`: the check holds, or its fault is acceptable (it never is: `Good`). -/
  | assert {Q S C E K} : (∀ R, Eval_op C S R → ∀ O, Assk E K R O → Good Q O) →
      Wp F Γ (.s_assert C E K) Q S
  /-- `exec_switch`: the scrutinee evaluates, and the cases are proved for its value. -/
  | switch {Q S Op Cs} : (∀ k, ¬ Eval_op Op S (.rs_flt k)) →
      (∀ S' V, Eval_op Op S (.rs_ok S' V) → WpCases F Γ Cs V Q S') → Wp F Γ (.s_switch Op Cs) Q S
  /-- `exec_switch_discr`. -/
  | switchd {Q S P T Cs} : (∀ k, ¬ Eval_rv (.rv_discr P T) S (.rs_flt k)) →
      (∀ S' V, Eval_rv (.rv_discr P T) S (.rs_ok S' V) → WpCases F Γ Cs V Q S') →
      Wp F Γ (.s_switchd P T Cs) Q S
  /-- `exec_seq`, as `WpD.seq`: `M` is the intermediate assertion. -/
  | seq {Q S A B} (M : St → Prop) : Wp F Γ A (onOk M Q) S → (∀ τ, M τ → Wp F Γ B Q τ) →
      Wp F Γ (.s_seq A B) Q S
  /-- `exec_loop`, as `WpD.whileDo`: `I` is the invariant. -/
  | loop {Q S B} (I : St → Prop) : I S → (∀ τ, I τ → Wp F Γ B (onLoop I Q) τ) →
      Wp F Γ (.s_loop B) Q S
  /-- `exec_break`. -/
  | brk {Q S N} : Good Q (.o_break N S) → Wp F Γ (.s_break N) Q S
  /-- `exec_continue`. -/
  | cont {Q S N} : Good Q (.o_continue N S) → Wp F Γ (.s_continue N) Q S
  /-- `exec_return`. -/
  | ret {Q S} : Good Q (.o_ret S) → Wp F Γ .s_return Q S
  /-- `exec_call` by contract, as `WpD.call`: the arguments evaluate and meet `c.pre`; every
  result `c.post` admits, written back, is acceptable. -/
  | call {Q S G Os P} (c : CallSpec) : Γ G = some c → (∀ k, ¬ Eval_ops Os S (.rs_flt k)) →
      (∀ S' As, Eval_ops Os S (.rs_ok S' As) →
        c.pre As S' ∧ ∀ C, c.post As S' C → ∀ O, Cok P C O → Good Q O) →
      Wp F Γ (.s_call G Os P) Q S
  /-- `exec_call` through the relation: for builtins, and for opaque functions answered by the
  trace (with `TraceOk` among the hypotheses). -/
  | call_rel {Q S G Os P} : (∀ R, Eval_ops Os S R → ∀ O, Callk F G P R O → Good Q O) →
      Wp F Γ (.s_call G Os P) Q S

/-- The cases of a switch on the value `V`, from the state `S`. -/
inductive WpCases (F : Fntable) (Γ : Contracts) : Stmt → Val → (Outcome → Prop) → St → Prop where
  /-- `exec_switch_case`: `exec_switch_hit` when `V` is `C`, `exec_switch_miss` when not. -/
  | case {Q S V C B Rest} : (∀ K, Veqs V C K → K = .k1 → Wp F Γ B Q S) →
      (∀ K, Veqs V C K → K = .k0 → WpCases F Γ Rest V Q S) → WpCases F Γ (.s_case C B Rest) V Q S
  /-- `exec_switch_fallback`. -/
  | default {Q S V B} : Wp F Γ B Q S → WpCases F Γ (.s_default B) V Q S
end

end LambdaHoare.Rust.Proof
