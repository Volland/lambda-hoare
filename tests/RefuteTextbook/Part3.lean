import LambdaHoare
import LHL.Bench.Textbook.MatElemB
import LHL.Bench.Textbook.Max3B
import LHL.Bench.Textbook.MeanPositiveA
import LHL.Bench.Textbook.NaiveMatchB
import LHL.Bench.Textbook.NestedCountB
import LHL.Bench.Textbook.ParityLoopB

/-!
# Textbook-83 negatives, part 3 of 4

Each theorem is its task template's `_not_ok` statement, closed by `lh_refute`. A refutation is
about the program under LHL's semantics; tasks not listed here are not claimed correct.
-/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

theorem matElemB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.MatElemB.spec LHL.Bench.Textbook.MatElemB.program := by
  lh_refute

theorem max3B_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.Max3B.spec LHL.Bench.Textbook.Max3B.program := by
  lh_refute

theorem meanPositiveA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.MeanPositiveA.spec LHL.Bench.Textbook.MeanPositiveA.program := by
  lh_refute

theorem naiveMatchB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.NaiveMatchB.spec LHL.Bench.Textbook.NaiveMatchB.program := by
  lh_refute

theorem nestedCountB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.NestedCountB.spec LHL.Bench.Textbook.NestedCountB.program := by
  lh_refute

theorem parityLoopB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.ParityLoopB.spec LHL.Bench.Textbook.ParityLoopB.program := by
  lh_refute

end LambdaHoare.Test.Textbook
