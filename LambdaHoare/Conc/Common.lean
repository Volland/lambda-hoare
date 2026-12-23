import Lean
import LHL.Core

/-!
# Helpers of the concurrency search (M6)

Text and tactic helpers `lh_conc_refute` shares with the first M2 run's `lh_refute` (main,
9fbc077). This line's M2 (`LambdaHoare/Refute.lean`) is built differently and does not export
them, so the concurrency layer keeps its own copy. Untrusted: nothing here is part of a statement.
-/

namespace LambdaHoare.Conc.Common

open Lean Meta Elab Tactic

/-- ELPI step budget for one concurrency search query. -/
def searchSteps : Nat := 100000000000

/-- The entry state with globals `gs` and arrays `ars` (locals zero). -/
def mkState (gs : List (String × Int)) (ars : List (String × List Int)) : LHL.State :=
  { glob := { vars := fun x => (gs.lookup x.name).getD 0, arrs := fun a => (ars.lookup a.name).getD [] },
    loc := fun _ => 0 }

/-- A string as a Lean string literal. -/
def strLit (s : String) : String := (repr s).pretty

/-- An integer as Lean source, parenthesised when negative. -/
def intSrc (v : Int) : String := if v < 0 then s!"({v})" else toString v

/-- An integer list as Lean source. -/
def listSrc (l : List Int) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

/-- The search domain as printed in reports: `{-3, …, 3}` plus harvested constants. -/
def domText (dom : List Int) : String :=
  let base : List Int := [-3, -2, -1, 0, 1, 2, 3]
  let extra := (dom.filter (fun v => !base.contains v)).toArray.qsort (· < ·) |>.toList
  if extra.isEmpty then "{-3, …, 3}"
  else "{-3, …, 3} ∪ {" ++ ", ".intercalate (extra.map toString) ++ "}"

/-- Milliseconds as seconds with one decimal. -/
def secs (ms : Nat) : String :=
  let t := ms / 100
  s!"{t / 10}.{t % 10} s"

/-- The module prefix of a spec constant and the definitions of that module it reaches. -/
def specInfo (s : Expr) : MetaM (String × List Name) := do
  match s.constName? with
  | none => return ("", [])
  | some n =>
    let pre := n.getPrefix
    let env ← getEnv
    let mut seen : NameSet := {}
    let mut todo : List Name := [n]
    let mut out : Array Name := #[]
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let some v := ci.value? | continue
      unless ci matches .defnInfo _ do continue
      out := out.push c
      for d in v.getUsedConstants do
        if pre.isPrefixOf d && !seen.contains d && !d.isInternal then
          todo := d :: todo
    return (pre.toString, out.toList)

/-- Run tactic source `tac` on a fresh goal `ty`; the closed term, or `none` (state restored). -/
def proveBy (ty : Expr) (tac : String) : TacticM (Option Expr) := do
  let st ← saveState
  try
    let stx ← match Parser.runParserCategory (← getEnv) `tactic tac with
      | .ok s => pure s
      | .error _ => return none
    let mv ← mkFreshExprMVar ty
    let gs ← Term.withoutErrToSorry <| withoutRecover <| Tactic.run mv.mvarId! (evalTactic stx)
    if gs.isEmpty then
      let e ← instantiateMVars mv
      if e.hasMVar then st.restore; return none
      return some e
    else
      st.restore; return none
  catch _ =>
    st.restore; return none

end LambdaHoare.Conc.Common
