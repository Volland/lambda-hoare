import LambdaHoare
import LHL.Bench.Textbook.ArrayMaxB
import LHL.Bench.Textbook.KadaneB

/-!
# `lh_refute` failures

Every way the search can come back empty-handed, with the message it gives. None of them says
the program is correct: "not refuted" is all a failed search means.

`#lh_refute_fails goal (opts) contains ["…", …]` runs `lh_refute` on a fresh goal and checks that
it fails with a message holding each string; it declares nothing.
-/

namespace LambdaHoare.Test.RefuteFailures
open Lean Elab Command Term Meta

syntax lhRefuteFailOpt := " (" ident " := " term ")"

/-- Run `tac` on a fresh goal `ty`; it must fail with a message containing every string. -/
def expectFailure (ty : Syntax) (tac : Syntax) (needles : Array String) : CommandElabM Unit :=
  liftTermElabM do
    let t ← elabType ty
    let mv ← mkFreshExprMVar t
    let msg ← try
        let _ ← Tactic.run mv.mvarId! (Tactic.evalTactic tac)
        throwError "#lh_refute_fails: lh_refute succeeded"
      catch e => e.toMessageData.toString
    if msg.startsWith "#lh_refute_fails" then throwError msg
    for n in needles do
      unless (msg.splitOn n).length > 1 do
        throwError "#lh_refute_fails: the message lacks {repr n}:\n{msg}"
    logInfo m!"failed as expected: {(msg.splitOn "\n").head!}"

elab "#lh_refute_fails " ty:term:max opts:(lhRefuteFailOpt)* " contains " "[" ns:str,* "]" : command => do
  let optsStx := opts.map (fun o => o.raw)
  let tac ← `(tactic| lh_refute)
  -- splice the options into the tactic's option list
  let tac := tac.raw.setArg 1 (mkNullNode optsStx)
  expectFailure ty tac (ns.getElems.map (·.getString))

/-- `#lh_refute_fails_with (tac) goal contains [...]`: the same with another tactic. -/
elab "#lh_refute_fails_with " "(" tac:tactic ")" ty:term:max " contains " "[" ns:str,* "]" : command =>
  expectFailure ty tac (ns.getElems.map (·.getString))

-- @tg: verifies:: [[openspec:lh-refute#Honest failure reports#Nothing found for svSafe]]
/-- info: failed as expected: lh_refute: no counterexample found -/
#guard_msgs in
#lh_refute_fails (¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svSafe) contains [
  "domain:   ints {-3, …, 3} ∪ {99, 100, 101, 199, 200, 201}",
  "candidates up to |·| = 201", "fuel ≤ 10000",
  "\nThis does not mean the program is correct."]

-- @tg: verifies:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening#Limits are configurable]]
/-- info: failed as expected: lh_refute: timeout after 1 s -/
#guard_msgs in
#lh_refute_fails (¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy) (fuel := 3) (timeout := 1)
  contains ["fuel ≤ 3", "out of fuel", "timeout 1 s", "This does not mean the program is correct."]

-- @tg: verifies:: [[openspec:lh-refute#Precondition filtering#Undecidable precondition is refused]]
/-- info: failed as expected: lh_refute: precondition is not decidable (no ELPI reflection, no Decidable instance): ∃ k, σ.gv "d" = 2 * k -/
#guard_msgs in
#lh_refute_fails (¬ LHL.Holds ⟨fun σ => ∃ k : Int, σ.gv "d" = 2 * k, fun _ _ => True⟩ LHL.Examples.divProg)
  contains ["This does not mean the program is correct."]

-- @tg: verifies:: [[openspec:lh-refute#Honest failure reports#Timeout reports what was covered]]
/-- info: failed as expected: lh_refute: timeout after 1 s -/
#guard_msgs in
#lh_refute_fails (¬ LHL.Holds LHL.Bench.Textbook.ArrayMaxB.spec LHL.Bench.Textbook.ArrayMaxB.program) (timeout := 1)
  contains ["candidates up to |·| = ", "This does not mean the program is correct."]

-- `kadaneB` without `using`: the search finds the entry, tiers 1 and 2 fail, and the open goal
-- is reported (`tests/RefuteTextbook/Part2.lean` closes it with a `using` tactic).
/-- info: failed as expected: lh_refute: postcondition witness needs a proof (tier 3) -/
#guard_msgs in
#lh_refute_fails (¬ LHL.Holds LHL.Bench.Textbook.KadaneB.spec LHL.Bench.Textbook.KadaneB.program) contains [
  "counterexample: entry n = 1, a = [-1]", "best = 0",
  "¬ LHL.Spec.post LHL.Bench.Textbook.KadaneB.spec"]

/-- info: failed as expected: lh_refute: the goal is not of the form ¬ LHL.Holds S P -/
#guard_msgs in
#lh_refute_fails (LHL.Holds LHL.Examples.safetySpec LHL.Examples.svSafe) contains ["goal:"]

/-! ## Mirror disagreement

The search runs on a copy of `lh_refute`'s ELPI program with `RefuteFixtures/lh_wrong_assert.elpi`
accumulated before the big-step clauses, so ELPI reports an assertion failure for `svSafe` at
`x = 99`. The kernel's replay of that run exits normally and the tactic must say so, not move on
to another candidate. The same run is a regression case in `tests/Differential.lean`. -/

end LambdaHoare.Test.RefuteFailures

open Elpi.Cmd

elpi_program lh_refute_wrong_elpi
elpi_accumulate lh_refute_wrong_elpi lp%{ accumulate lean. }%
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_ast.elpi"
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_eval.elpi"
elpi_accumulate lh_refute_wrong_elpi file "RefuteFixtures/lh_wrong_assert.elpi"
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_bigstep.elpi"
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_show.elpi"
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_assn.elpi"
elpi_accumulate lh_refute_wrong_elpi file "../elpi/lh_search.elpi"

namespace LambdaHoare.Test.RefuteFailures
open Lean Elab Tactic

/-- `lh_refute` on the wrong clause file. -/
elab "lh_refute_wrong_mirror" : tactic =>
  LambdaHoare.Refute.run lh_refute_wrong_elpi {} none false

-- @tg: verifies:: [[openspec:lh-refute#Kernel replay is the reference#The kernel wins a disagreement]]
/-- info: failed as expected: lh_refute: mirror disagreement: ELPI says assertionFailed, kernel run says ok (svSafe, oracle [99], fuel 100) -/
#guard_msgs in
#lh_refute_fails_with (lh_refute_wrong_mirror) (¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svSafe)
  contains ["mirror disagreement"]

end LambdaHoare.Test.RefuteFailures
