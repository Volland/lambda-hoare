import Lean.Elab.Tactic.Simproc

/-!
# Region tactics: the normalization λHoare's residual goals go through

`lh_destruct` and `lh_revert_all`, used by `lh_wp`, `lh_hoare` (`LambdaHoare/Proof.lean`
`closeResidual`) and `lh_vcgen` (`LambdaHoare/Vcgen.lean` `closeVc`).  `lh_export`
(`LambdaHoare/Export.lean`) copies the text between the `@region` markers into every exported task
region, so a graded proof runs exactly this code.  It therefore imports only what LHL's hoare and
wp scopes import (`Lean.Elab.Tactic.Simproc`), and declares nothing `partial` or `unsafe` (LHL's
check C6).
-/

namespace LambdaHoare.Region

-- @region begin
open Lean Meta Elab Tactic in
/-- Split every hypothesis that is a conjunction or an existential (at most `fuel` times). -/
def lhDestructHyps : Nat → MVarId → MetaM MVarId
  | 0, g => pure g
  | fuel + 1, g => g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isLet then continue
      let t ← whnf (← instantiateMVars d.type)
      if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
        let gs ← g.cases d.fvarId
        if h : gs.size = 1 then return ← lhDestructHyps fuel gs[0].mvarId
    return g

open Lean Meta in
/-- The frame equations among the hypotheses: `τ.glob = e` and `τ.loc x = e` with `τ` a
    variable, by which a later state is rewritten to an earlier one. -/
def lhFrameEqs (g : MVarId) : MetaM (Array FVarId) := g.withContext do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    let some (_, l, _) := (← instantiateMVars d.type).eq? | continue
    let isFrame := (l.isAppOfArity `LHL.State.glob 1 && l.appArg!.isFVar) ||
      (l.isAppOfArity `LHL.State.loc 2 && (l.getArg! 0).isFVar)
    if isFrame then out := out.push d.fvarId
  return out

open Lean Meta Elab Tactic in
/-- Split the hypotheses, substitute variable equations, and rewrite the other hypotheses by
    the frame equations. -/
elab "lh_destruct" : tactic => do
  let [g] ← getUnsolvedGoals | return
  setGoals [← lhDestructHyps 10000 g]
  try evalTactic (← `(tactic| subst_vars)) catch _ => pure ()
  let [g] ← getUnsolvedGoals | return
  let mut g := g
  for h in ← lhFrameEqs g do
    let r : Option MVarId ← g.withContext do
      unless (← getLCtx).contains h do return some g
      let thms ← ({} : SimpTheorems).add (.fvar h) #[] (mkFVar h)
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let others := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail || d.isLet || d.fvarId == h then acc else acc.push d.fvarId
      let others ← others.filterM fun f => do return (← inferType (← f.getType)).isProp
      try
        match (← simpGoal g ctx (fvarIdsToSimp := others)).1 with
        | none => return none
        | some (_, g') => return some g'
      catch _ => return some g
    match r with
    | none => setGoals []; return
    | some g' => g := g'
  setGoals [g]

open Lean Meta Elab Tactic in
/-- Revert every hypothesis, for LHL's `vc_gen` and `vc_intros`. -/
elab "lh_revert_all" : tactic => do
  let g ← getMainGoal
  let fvs ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g) ← g.revert fvs (preserveOrder := true)
  replaceMainGoal [g]
-- @region end

end LambdaHoare.Region
