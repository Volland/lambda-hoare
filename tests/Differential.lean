import Differential.Examples
import Differential.Random

/-!
# Differential agreement with `LHL.Interp.run`

The 12 example programs (`Differential/Examples.lean`) and the 200 generated programs
(`Differential/Random.lean`, `scripts/gen-random-programs.py`) against LHL's reference
interpreter, then the regression section: every disagreement found while building the mirror,
kept as a named case. The reference wins: a fix changes ELPI clauses, never an expectation.
-/

namespace LambdaHoare.Test
open LHL LHL.Interp

-- @tg: verifies:: [[openspec:lh-exec#Differential agreement with LHL Interp#Example programs agree]]
-- @tg: verifies:: [[openspec:lh-exec#Differential agreement with LHL Interp#Random programs agree]]
-- @tg: verifies:: [[openspec:lh-exec#Oracle-mode runs are deterministic#Differential suite checks solution counts]]
-- @tg: verifies:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr#Evaluation agrees with LHL on random expressions]]
/--
info: differential: 212/212 agree
deterministic: 238/238
-/
#guard_msgs in
#lh_diff_total

/-! ## Regressions -/

/-- Two arrays of different declared sizes. The mirror's printer once shared a `_` between the
iterations of a `std.map` (ELPI clause-level variable), so the second array's size had to unify
with the first's and the run printed nothing (generated program `gen005`). -/
def regTwoArrays : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("b", 4)]
  procs := [("main", proc [] ["x"] ("x" ::= A "a" 0 + A "b" 3))]
  main := "main"

/-- A loop guard that faults: one outcome only. -/
def regFaultingGuard : Program where
  ints := []
  arrays := [("a", 0)]
  procs := [("main", proc [] ["i"] (WHILE (A "a" 5 >? 0) ("i" ::= V "i" + 1)))]
  main := "main"

/-- Calls of an undefined procedure (programs `LHL.checkProgram` rejects; the semantics still
defines them: `call_undef`, `lcall_undef`). -/
def regUndefCall : Program where
  ints := []
  arrays := []
  procs := [("main", proc [] ["x"] (CALL "nope" [1]))]
  main := "main"

def regUndefLCall : Program where
  ints := []
  arrays := []
  procs := [("main", proc [] ["x"] ("x" ::= CALL "nope" []))]
  main := "main"

-- @tg: verifies:: [[openspec:lh-exec#Oracle-mode runs are deterministic#Faulting guard has one outcome]]
-- @tg: verifies:: [[openspec:lh-exec#Differential agreement with LHL Interp#The reference wins on disagreement]]
-- @tg: verifies:: [[openspec:lh-refute#Kernel replay is the reference#The kernel wins a disagreement]]
def regressionCases : List Case := [
  { name := "regTwoArrays", prog := regTwoArrays, globals := [("n", 2)], arrays := [("a", [7, 8]), ("b", [1, 2, 3, 4])] },
  { name := "regFaultingGuard", prog := regFaultingGuard, fuel := 10 },
  { name := "regUndefCall", prog := regUndefCall },
  { name := "regUndefLCall", prog := regUndefLCall },
  -- the run of the wrong-derivation test (tests/Exec/Reify.lean), kept as a case
  { name := "searchProg/false-branch", prog := LHL.Examples.searchProg, globals := [("n", 3)],
    arrays := [("a", [5, 1, 7])], fuel := 20 },
  -- the simulated mirror disagreement of tests/RefuteFailures.lean (lh-refute): with the right
  -- clauses the mirror agrees that `svSafe` passes its assertion at `x = 99`
  { name := "svSafe/oracle-99", prog := LHL.Examples.svSafe, havoc := [99], fuel := 100 } ]

/--
info: differential: 6/6 agree
deterministic: 6/6
-/
#guard_msgs (substring := true) in
#lh_diff regressionCases

end LambdaHoare.Test
