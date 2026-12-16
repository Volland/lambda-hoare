import LambdaHoare
import LHL.Bench.Textbook.MatElemB
import LHL.Bench.Textbook.Max3B
import LHL.Bench.Textbook.MeanPositiveA
import LHL.Bench.Textbook.NaiveMatchB
import LHL.Bench.Textbook.NestedCountB
import LHL.Bench.Textbook.ParityLoopB

/-! Textbook-83 negatives, part 3 of 4 (M2): each `_not_ok` statement as in LHL's task template
`tasks/textbook/wp/<task>.lean`, closed by `lh_refute`. -/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

open LHL LHL.Bench.Textbook

theorem matElemB_not_ok : ¬ Holds MatElemB.spec MatElemB.program := by
  lh_refute

theorem max3B_not_ok : ¬ Holds Max3B.spec Max3B.program := by
  lh_refute

theorem meanPositiveA_not_ok : ¬ Holds MeanPositiveA.spec MeanPositiveA.program := by
  lh_refute

theorem naiveMatchB_not_ok : ¬ Holds NaiveMatchB.spec NaiveMatchB.program := by
  lh_refute

theorem nestedCountB_not_ok : ¬ Holds NestedCountB.spec NestedCountB.program := by
  lh_refute

theorem parityLoopB_not_ok : ¬ Holds ParityLoopB.spec ParityLoopB.program := by
  lh_refute

end LambdaHoare.Test.Textbook
