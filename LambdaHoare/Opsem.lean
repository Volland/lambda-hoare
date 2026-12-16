import LambdaHoare.Proof
import LambdaHoare.Opsem.Rules

/-!
# `lh_opsem`: proofs of `LHL.Holds` from the big-step semantics

`theorem x_ok : LHL.Holds S P := by lh_opsem cert:=x.cert` closes the goal with
`LambdaHoare.Opsem.holds_of_specs h hmain` (`LambdaHoare/Opsem/Rules.lean`): `h` derives each
certificate contract by its procedure's body, `hmain` derives `main`'s body from every entry state,
both by `SafeD` terms that soundness (`safe_of`, by induction on `BigStep`) turns into `LHL.Safe`.
The terms come from M3's WP clauses (`elpi/lh_wp.elpi`) with `LHL.WP.WpD.<rule>` read as
`LambdaHoare.Opsem.SafeD.<rule>` by the table of `elpi/lh_opsem.elpi`: `SafeD` has `WpD`'s rules,
restated inside the opsem scope.
Residual goals are closed by `first | omega | simp_all` after evaluation by the definitions of
`LHL.Core` alone (no `LHL.Lib.Eval`, no `wp_eval`), then by the `using` tactic if one is given.
-/

namespace LambdaHoare.Opsem

open Lean Meta Elab Tactic LambdaHoare.Proof

-- @tg: implements:: [[openspec:lh-opsem#lh_opsem proves LHL.Holds]]
-- @tg: implements:: [[openspec:lh-opsem#Opsem proofs stay inside the opsem scope]]

def opsemMethod : Method where
  tactic := "lh_opsem"
  arm := "opsem"
  residual := ["(opsem_eval_omega <;> omega)", "omega", "simp_all"]
  normalize := "opsem_eval at *"
  query := "lh.opsem.q"
  doc := "docs/opsem.md"
  stmt := ``LHL.Holds
  ofSpecs := ``LambdaHoare.Opsem.holds_of_specs
  specOf := ``LambdaHoare.Opsem.specOf
  rule := fun
    | "whileDo" => "SafeD.whileDo — Opsem/Rules.lean (BigStep.while_* — Core.lean:L554)"
    | "call" => "SafeD.call — Opsem/Rules.lean (BigStep.call_* — Core.lean:L491)"
    | "seq" => "SafeD.seq — Opsem/Rules.lean (BigStep.seq_* — Core.lean:L533)"
    | "exit" => "SafeD.ret/retv/skip — Opsem/Rules.lean (BigStep.ret — Core.lean:L483)"
    | _ => "SafeD leaf — Opsem/Rules.lean"
  parts := fun t => do
    let t ← whnfR t
    unless t.isAppOfArity ``LambdaHoare.Opsem.SafeD 5 do
      throwError "lh_opsem: expected a SafeD goal, got {t}"
    let a := t.getAppArgs
    return (a[4]!, a[3]!, fun s q => mkAppN t.getAppFn #[a[0]!, a[1]!, a[2]!, q, s])

syntax (name := lhOpsem) "lh_opsem" (" cert:=" ident)? (" using " tacticSeq)? : tactic

@[tactic lhOpsem] unsafe def evalLhOpsem : Tactic := fun stx => do
  let cert := if stx[1].getNumArgs > 0 then some stx[1][1] else none
  let tac := if stx[2].getNumArgs > 0 then some stx[2][1] else none
  let h0 ← IO.getNumHeartbeats
  run opsemMethod cert tac
  trace[lh.bench] "heartbeats {((← IO.getNumHeartbeats) - h0) / 1000}"

end LambdaHoare.Opsem
