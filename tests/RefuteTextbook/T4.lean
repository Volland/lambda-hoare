import LambdaHoare
import LHL.Bench.Textbook.PowFastA
import LHL.Bench.Textbook.ReverseInPlaceA
import LHL.Bench.Textbook.SelectionSortA
import LHL.Bench.Textbook.SwapIdxB
import LHL.Bench.Textbook.TransposeB

/-! Textbook-83 negatives, part 4 of 4 (M2): each `_not_ok` statement as in LHL's task template
`tasks/textbook/wp/<task>.lean`, closed by `lh_refute`. -/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

open LHL LHL.Bench.Textbook

theorem powFastA_not_ok : ¬ Holds PowFastA.spec PowFastA.program := by
  lh_refute

theorem reverseInPlaceA_not_ok : ¬ Holds ReverseInPlaceA.spec ReverseInPlaceA.program := by
  lh_refute

theorem selectionSortA_not_ok : ¬ Holds SelectionSortA.spec SelectionSortA.program := by
  lh_refute

theorem swapIdxB_not_ok : ¬ Holds SwapIdxB.spec SwapIdxB.program := by
  lh_refute

theorem transposeB_not_ok : ¬ Holds TransposeB.spec TransposeB.program := by
  lh_refute

end LambdaHoare.Test.Textbook
