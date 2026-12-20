import LambdaHoare

/-! Test helpers for the proof-layer tactics (`lh_wp`, `lh_hoare`): their messages carry timings, so tests check
stable fragments.

`#lh_expect_ok ["…", …] : T by tac` runs `tac` on a goal `T`, requires it to close, and requires
every fragment in the messages it logged. `#lh_expect_fail ["…", …] : T by tac` requires `tac` to
fail, and every fragment in its error. Neither adds a declaration. -/

namespace LambdaHoare.Test

open Lean Elab Command Term Meta Tactic

def runCapture (ty : Syntax) (tac : Syntax) : TermElabM (String × Option String) := do
  let ty ← elabType ty
  let mv ← mkFreshExprMVar ty
  let saved := (← getThe Core.State).messages
  modifyThe Core.State fun s => { s with messages := {} }
  let err ← try
      let gs ← Tactic.run mv.mvarId! (evalTactic tac)
      if !gs.isEmpty then throwError "goals remain"
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  let logged := (← getThe Core.State).messages
  modifyThe Core.State fun s => { s with messages := saved }
  let mut text := ""
  for m in logged.toList do
    text := text ++ (← m.data.toString) ++ "\n"
  return (text, err)

def checkFrags (what text : String) (frags : Array StrLit) : CommandElabM Unit := do
  for f in frags do
    unless (text.splitOn f.getString).length > 1 do
      throwError "{what} lacks {repr f.getString}:\n{text}"

elab "#lh_expect_ok " "[" frags:str,* "]" " : " ty:term " by " tac:tacticSeq : command => do
  let (text, err) ← liftTermElabM (runCapture ty tac)
  if let some e := err then throwError "expected the tactic to close the goal, it failed:\n{e}"
  checkFrags "the trace" text frags.getElems

elab "#lh_expect_fail " "[" frags:str,* "]" " : " ty:term " by " tac:tacticSeq : command => do
  let (_, err) ← liftTermElabM (runCapture ty tac)
  let some e := err | throwError "expected the tactic to fail, it closed the goal"
  checkFrags "the error" e frags.getElems

end LambdaHoare.Test
