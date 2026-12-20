import LambdaHoare
import LHL.Bench.Textbook.DivModA
import LHL.Bench.Textbook.DivSafeB
import LHL.Bench.Textbook.GaussSumB
import LHL.Bench.Textbook.InsertionSortA
import LHL.Bench.Textbook.IsqrtB
import LHL.Bench.Textbook.KadaneB

/-!
# Textbook-83 negatives, part 2 of 4

Each theorem is its task template's `_not_ok` statement, closed by `lh_refute`. A refutation is
about the program under LHL's semantics; tasks not listed here are not claimed correct.
-/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

theorem divModA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.DivModA.spec LHL.Bench.Textbook.DivModA.program := by
  lh_refute

theorem divSafeB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.DivSafeB.spec LHL.Bench.Textbook.DivSafeB.program := by
  lh_refute

theorem gaussSumB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.GaussSumB.spec LHL.Bench.Textbook.GaussSumB.program := by
  lh_refute

theorem insertionSortA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.InsertionSortA.spec LHL.Bench.Textbook.InsertionSortA.program := by
  lh_refute

theorem isqrtB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.IsqrtB.spec LHL.Bench.Textbook.IsqrtB.program := by
  lh_refute

-- @tg: verifies:: [[openspec:lh-refute#Postcondition witness#Undecidable postcondition asks for a witness proof]]
theorem kadaneB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.KadaneB.spec LHL.Bench.Textbook.KadaneB.program := by
  -- tier 3: `IsMaxSlice` quantifies over unbounded `i l : Nat`; the counterexample is
  -- `n = 1`, `a = [-1]`, `best = 0`, and no slice of `[-1]` sums to `0`
  lh_refute using
    intro e hb hpost
    simp only [decide_eq_true_eq] at hb
    obtain ⟨⟨⟨i, l, hl, hil, hs⟩, -⟩, -⟩ := hpost
    simp [LHL.State.lv, LHL.State.arr, LHL.upd, hb.2] at hil hs
    have hi : i = 0 := by omega
    have hl1 : l = 1 := by omega
    subst hi hl1; simp at hs

end LambdaHoare.Test.Textbook
