import LambdaHoare
import LHL.Bench.Textbook.DivModA
import LHL.Bench.Textbook.DivSafeB
import LHL.Bench.Textbook.GaussSumB
import LHL.Bench.Textbook.InsertionSortA
import LHL.Bench.Textbook.IsqrtB
import LHL.Bench.Textbook.KadaneB

/-! Textbook-83 negatives, part 2 of 4 (M2): each `_not_ok` statement as in LHL's task template
`tasks/textbook/wp/<task>.lean`, closed by `lh_refute`. -/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

open LHL LHL.Bench.Textbook

theorem divModA_not_ok : ¬ Holds DivModA.spec DivModA.program := by
  lh_refute

theorem divSafeB_not_ok : ¬ Holds DivSafeB.spec DivSafeB.program := by
  lh_refute

theorem gaussSumB_not_ok : ¬ Holds GaussSumB.spec GaussSumB.program := by
  lh_refute

theorem insertionSortA_not_ok : ¬ Holds InsertionSortA.spec InsertionSortA.program := by
  lh_refute

theorem isqrtB_not_ok : ¬ Holds IsqrtB.spec IsqrtB.program := by
  lh_refute

-- @tg: verifies:: [[openspec:lh-refute#Postcondition witness#Undecidable postcondition asks for a witness proof]]
/-- Tier 3: `IsMaxSlice` has an unbounded `∃`, so the witness is a short proof that no slice
of `[-1]` sums to the returned `0`. -/
theorem kadaneB_not_ok : ¬ Holds KadaneB.spec KadaneB.program := by
  lh_refute using
    intro e hb hpost
    simp only [decide_eq_true_eq] at hb
    simp only [KadaneB.spec, KadaneB.IsMaxSlice, KadaneB.Slice, LHL.State.arr, LHL.State.lv,
      LHL.upd, hb] at hpost
    obtain ⟨⟨⟨i, l, hl, hil, hs⟩, _⟩, _⟩ := hpost
    simp at hil hs
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 1 := by omega
    simp at hs

end LambdaHoare.Test.Textbook
