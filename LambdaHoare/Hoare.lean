import LambdaHoare.Proof

/-!
# `lh_hoare`: proofs of `LHL.Hoare.ProgramProvable`

`theorem x_ok : LHL.Hoare.ProgramProvable S P := by lh_hoare cert:=x.cert` closes the goal with
`LHL.Hoare.programProvable_of_specs h hmain` (`LHL/Hoare/HoareHelpers.lean:1768`): `h` derives each
certificate contract by its procedure's body, `hmain` derives `main`'s body from every entry
state, both by `HoareP` derivations built in ELPI (`elpi/lh_hoare.elpi`) from LHL's backward
rules, joined to the entry condition `σ = σ₀` by `strengthen`.  Residual goals are closed by
`first | hoare_simp_omega | hoare_arith | omega | simp_all`, then by the `using` tactic if one is
given.
-/

namespace LambdaHoare.Hoare

open Lean Meta Elab Tactic LambdaHoare.Proof LambdaHoare.Cert

-- @tg: implements:: [[openspec:lh-hoare#lh_hoare proves LHL.Hoare.ProgramProvable]]
-- @tg: implements:: [[openspec:lh-proof-layer#Residual goals by method]]

def hoareMethod : Method where
  tactic := "lh_hoare"
  arm := "hoare"
  residual := ["hoare_simp_omega", "hoare_arith", "omega", "simp_all"]
  normalize := "(try simp only [LHL.Hoare.SeqPost, LHL.Hoare.LoopPost] at *); hoare_simp at *"
  query := "lh.hoare.q"
  doc := "docs/proof-layer.md#residual-goals"
  stmt := ``LHL.Hoare.ProgramProvable
  ofSpecs := ``LHL.Hoare.programProvable_of_specs
  rule := fun
    | "whileDo" => "HoareP.whileDo — Hoare/Hoare.lean:L133"
    | "call" => "HoareP.call — Hoare/Hoare.lean:L113"
    | "seq" => "HoareP.seq — Hoare/Hoare.lean:L124"
    | "exit" => "HoareP.ret/retv/skip — Hoare/Hoare.lean:L81"
    | _ => "HoareP leaf — Hoare/Hoare.lean:L79"
  parts := fun t => do
    let t ← whnfR t
    unless t.isAppOfArity ``LHL.Hoare.HoareP 5 do
      throwError "lh_hoare: expected a HoareP goal, got {t}"
    let a := t.getAppArgs
    let .lam n ty b bi := a[2]! | throwError "lh_hoare: expected the entry condition `fun σ => σ = σ₀`, got {a[2]!}"
    let some (_, _, s) := b.eq? | throwError "lh_hoare: expected the entry condition `fun σ => σ = σ₀`, got {a[2]!}"
    if s.hasLooseBVars then throwError "lh_hoare: the entry state depends on σ: {a[2]!}"
    return (s, a[4]!, fun s' q =>
      mkAppN t.getAppFn #[a[0]!, a[1]!, .lam n ty (mkApp3 (mkConst ``Eq [1]) ty (.bvar 0) s') bi, a[3]!, q])

syntax (name := lhHoare) "lh_hoare" (" cert:=" ident)? (" candidates:=" ident)? (" using " tacticSeq)? : tactic

@[tactic lhHoare] unsafe def evalLhHoare : Tactic := fun stx => do
  let cert := if stx[1].getNumArgs > 0 then some stx[1][1] else none
  let cands := if stx[2].getNumArgs > 0 then some stx[2][1] else none
  let tac := if stx[3].getNumArgs > 0 then some stx[3][1] else none
  run hoareMethod cert tac cands

end LambdaHoare.Hoare
