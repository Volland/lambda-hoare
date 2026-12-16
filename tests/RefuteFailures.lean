import RefuteCheck
import LHL.Bench.Textbook.ArrayMaxB
import LHL.Bench.Textbook.KadaneB
import LHL.Bench.Svd.ArraysCopysome1B

/-! `lh_refute`'s failures (M2). Each states what was searched and ends with
"This does not mean the program is correct."; none adds a declaration. -/

namespace LambdaHoare.Test.RefuteFailures

open Elpi.Cmd LHL

-- @tg: verifies:: [[openspec:lh-refute#Honest failure reports#Nothing found for svSafe]]
#lh_expect_fail ["lh_refute: no counterexample found",
    "domain:   ints {-3, …, 3} ∪ {99, 100, 101, 199, 200, 201}; no arrays",
    "candidates up to |·| = ", "fuel ≤ 10000", " s\n",
    "This does not mean the program is correct."] :
    ¬ Holds Examples.safetySpec Examples.svSafe by
  lh_refute

-- @tg: verifies:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening#Limits are configurable]]
#lh_expect_fail ["fuel ≤ 3", "out of fuel", "timeout 1 s",
    "This does not mean the program is correct."] :
    ¬ Holds Examples.arrayMaxSpec Examples.arrayMaxBuggy by
  lh_refute (fuel := 3) (timeout := 1)

-- @tg: verifies:: [[openspec:lh-refute#Precondition filtering#Undecidable precondition is refused]]
#lh_expect_fail ["lh_refute: precondition is not decidable (no ELPI reflection, no Decidable instance): ∃ k, σ.gv \"d\" = 2 * k"] :
    ¬ Holds ⟨fun σ => ∃ k : Int, σ.gv "d" = 2 * k, fun _ _ => True⟩ Examples.divProg by
  lh_refute

-- `ArrayMaxB` is correct: its bounded search space (arrays of length ≤ 4) is exhausted well
-- inside the limit, and the report says only what was searched.
#lh_expect_fail ["candidates up to |·| = ", "timeout 1 s",
    "This does not mean the program is correct."] :
    ¬ Holds Bench.Textbook.ArrayMaxB.spec Bench.Textbook.ArrayMaxB.program by
  lh_refute (timeout := 1)

/-- A correct program with a havoc inside a loop: its candidates have no largest total, so the
search ends only by the timeout. -/
def havocLoop : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["i", "x"]
    (WHILE (V "i" <? G "n") (HAVOC "x" ;; "i" ::= V "i" + 1)))]
  main := "main"

-- @tg: verifies:: [[openspec:lh-refute#Honest failure reports#Timeout reports what was covered]]
#lh_expect_fail ["lh_refute: timeout after 1 s", "candidates up to |·| = ",
    "This does not mean the program is correct."] :
    ¬ Holds Examples.safetySpec LambdaHoare.Test.RefuteFailures.havocLoop by
  lh_refute (timeout := 1)

-- @tg: verifies:: [[openspec:lh-refute#Postcondition witness#Undecidable postcondition asks for a witness proof]]
#lh_expect_fail ["lh_refute: postcondition witness needs a proof (tier 3)",
    "first undecided candidate: entry n = 1, a = [0], oracle [], exit best = 0",
    "open:     ∀ e, ", "¬ LHL.Spec.post LHL.Bench.Textbook.KadaneB.spec",
    "`lh_refute using tac`", "This does not mean the program is correct."] :
    ¬ Holds Bench.Textbook.KadaneB.spec Bench.Textbook.KadaneB.program by
  lh_refute (timeout := 2)

-- @tg: verifies:: [[openspec:lh-refute#Honest failure reports#Nothing found for svSafe]]
-- An SVD program with two arrays of 200000 cells: nothing is run, and the report says why.
#lh_expect_fail ["lh_refute: no counterexample found",
    "arrays:   a1 has 200000 cells, a2 has 200000 cells, more than the 1024 the search builds: no candidate was run",
    "This does not mean the program is correct."] :
    ¬ Holds Bench.Svd.ArraysCopysome1B.spec Bench.Svd.ArraysCopysome1B.program by
  lh_refute

/-! ## The kernel wins a disagreement

A deliberately wrong clause, `99 * 2 = 200`, loaded ahead of the mirror only here: with it ELPI
sees `svSafe`'s assertion fail for the havoc choice `99`; LHL's interpreter (what the kernel's
`decide` runs) says the run ends normally. The case is kept in `tests/Differential.lean`. -/

elpi_program lh_refute_wrong
elpi_accumulate lh_refute_wrong lp%{ accumulate lean. }%
elpi_accumulate lh_refute_wrong file "../elpi/lh_ast.elpi"
elpi_accumulate lh_refute_wrong lp%{
  pred lh.ibop.apply i:lh.ibop, i:int, i:int, o:lh.res int.
  lh.ibop.apply ib.mul 99 2 (r.ok 200) :- !.
}%
elpi_accumulate lh_refute_wrong file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_refute_wrong file "../elpi/lh_eval.elpi"
elpi_accumulate lh_refute_wrong file "../elpi/lh_bigstep.elpi"
elpi_accumulate lh_refute_wrong file "../elpi/lh_show.elpi"
elpi_accumulate lh_refute_wrong file "../elpi/lh_search.elpi"

-- @tg: verifies:: [[openspec:lh-refute#Kernel replay is the reference#The kernel wins a disagreement]]
#lh_expect_fail ["lh_refute: mirror disagreement: ELPI says assertionFailed, kernel run says ok (svSafe, oracle [99], fuel 100)"] :
    ¬ Holds Examples.safetySpec Examples.svSafe by
  lh_refute_with lh_refute_wrong

end LambdaHoare.Test.RefuteFailures
