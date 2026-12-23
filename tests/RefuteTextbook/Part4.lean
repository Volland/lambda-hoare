import LambdaHoare
import LHL.Bench.Textbook.PowFastA
import LHL.Bench.Textbook.ReverseInPlaceA
import LHL.Bench.Textbook.SelectionSortA
import LHL.Bench.Textbook.SwapIdxB
import LHL.Bench.Textbook.TransposeB

/-!
# Textbook-83 negatives, part 4 of 4

Each theorem is its task template's `_not_ok` statement, closed by `lh_refute`. A refutation is
about the program under LHL's semantics; tasks not listed here are not claimed correct.
-/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

theorem powFastA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.PowFastA.spec LHL.Bench.Textbook.PowFastA.program := by
  lh_refute

theorem reverseInPlaceA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.ReverseInPlaceA.spec LHL.Bench.Textbook.ReverseInPlaceA.program := by
  lh_refute

theorem selectionSortA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.SelectionSortA.spec LHL.Bench.Textbook.SelectionSortA.program := by
  lh_refute

theorem swapIdxB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.SwapIdxB.spec LHL.Bench.Textbook.SwapIdxB.program := by
  lh_refute

theorem transposeB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.TransposeB.spec LHL.Bench.Textbook.TransposeB.program := by
  lh_refute

end LambdaHoare.Test.Textbook
