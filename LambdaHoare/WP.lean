import LambdaHoare.Proof

/-!
# `lh_wp`: proofs of `LHL.WP.ProgramProvable`

`theorem x_ok : LHL.WP.ProgramProvable S P := by lh_wp cert:=x.cert` closes the goal with
`LHL.WP.programProvable_of_specs h hmain` (`LHL/WP/WPHelpers.lean:1167`): `h` derives each
certificate contract by its procedure's body, `hmain` derives `main`'s body from every entry state,
both by `WpD` terms built in ELPI (`elpi/lh_wp.elpi`).  Residual goals are closed by
`first | wp_eval_omega | omega | simp_all`, then by the `using` tactic if one is given.
-/

namespace LambdaHoare.WP

open Lean Meta Elab Tactic LambdaHoare.Proof LambdaHoare.Cert

-- @tg: implements:: [[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable]]
-- @tg: implements:: [[openspec:lh-proof-layer#Residual goals by method]]

def wpMethod : Method where
  tactic := "lh_wp"
  arm := "wp"
  residual := ["wp_eval_omega", "omega", "simp_all"]
  normalize := "wp_eval at *"
  query := "lh.wp.q"
  doc := "docs/proof-layer.md#residual-goals"
  stmt := ``LHL.WP.ProgramProvable
  ofSpecs := ``LHL.WP.programProvable_of_specs
  rule := fun
    | "whileDo" => "WpD.whileDo — WP/WP.lean:L142"
    | "call" => "WpD.call — WP/WP.lean:L151"
    | "seq" => "WpD.seq — WP/WP.lean:L127"
    | "exit" => "WpD.ret/retv/skip — WP/WP.lean:L84"
    | _ => "WpD leaf — WP/WP.lean:L83"
  parts := fun t => do
    let t ← whnfR t
    unless t.isAppOfArity ``LHL.WP.WpD 5 do throwError "lh_wp: expected a WpD goal, got {t}"
    let a := t.getAppArgs
    return (a[4]!, a[3]!, fun s q => mkAppN t.getAppFn #[a[0]!, a[1]!, a[2]!, q, s])

syntax (name := lhWp) "lh_wp" (" cert:=" ident)? (" candidates:=" ident)? (" using " tacticSeq)? : tactic

@[tactic lhWp] unsafe def evalLhWp : Tactic := fun stx => do
  let cert := if stx[1].getNumArgs > 0 then some stx[1][1] else none
  let cands := if stx[2].getNumArgs > 0 then some stx[2][1] else none
  let tac := if stx[3].getNumArgs > 0 then some stx[3][1] else none
  run wpMethod cert tac cands

end LambdaHoare.WP
