import LambdaHoare
import LHL.Bench.Textbook.AbsValB
import LHL.Bench.Textbook.ArrayMaxA
import LHL.Bench.Textbook.AverageB
import LHL.Bench.Textbook.BinarySearchB
import LHL.Bench.Textbook.BubbleSortA
import LHL.Bench.Textbook.BucketizeB

/-! Textbook-83 negatives, part 1 of 4 (M2): each `_not_ok` statement as in LHL's task template
`tasks/textbook/wp/<task>.lean`, closed by `lh_refute`. -/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

open LHL LHL.Bench.Textbook

-- @tg: verifies:: [[openspec:lh-refute#Benchmark refutations#All 23 Textbook negatives refuted]]
theorem absValB_not_ok : ¬ Holds AbsValB.spec AbsValB.program := by
  lh_refute

theorem arrayMaxA_not_ok : ¬ Holds ArrayMaxA.spec ArrayMaxA.program := by
  lh_refute

theorem averageB_not_ok : ¬ Holds AverageB.spec AverageB.program := by
  lh_refute

theorem binarySearchB_not_ok : ¬ Holds BinarySearchB.spec BinarySearchB.program := by
  lh_refute

theorem bubbleSortA_not_ok : ¬ Holds BubbleSortA.spec BubbleSortA.program := by
  lh_refute

theorem bucketizeB_not_ok : ¬ Holds BucketizeB.spec BucketizeB.program := by
  lh_refute

end LambdaHoare.Test.Textbook
