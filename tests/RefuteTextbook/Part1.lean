import LambdaHoare
import LHL.Bench.Textbook.AbsValB
import LHL.Bench.Textbook.ArrayMaxA
import LHL.Bench.Textbook.AverageB
import LHL.Bench.Textbook.BinarySearchB
import LHL.Bench.Textbook.BubbleSortA
import LHL.Bench.Textbook.BucketizeB

/-!
# Textbook-83 negatives, part 1 of 4

Each theorem is its task template's `_not_ok` statement, closed by `lh_refute`. A refutation is
about the program under LHL's semantics; tasks not listed here are not claimed correct.
-/

set_option maxHeartbeats 4000000

namespace LambdaHoare.Test.Textbook

-- @tg: verifies:: [[openspec:lh-refute#Benchmark refutations#All 23 Textbook negatives refuted]]
theorem absValB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.AbsValB.spec LHL.Bench.Textbook.AbsValB.program := by
  lh_refute

theorem arrayMaxA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.ArrayMaxA.spec LHL.Bench.Textbook.ArrayMaxA.program := by
  lh_refute

theorem averageB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.AverageB.spec LHL.Bench.Textbook.AverageB.program := by
  lh_refute

theorem binarySearchB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.BinarySearchB.spec LHL.Bench.Textbook.BinarySearchB.program := by
  lh_refute

theorem bubbleSortA_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.BubbleSortA.spec LHL.Bench.Textbook.BubbleSortA.program := by
  lh_refute

theorem bucketizeB_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.BucketizeB.spec LHL.Bench.Textbook.BucketizeB.program := by
  lh_refute

end LambdaHoare.Test.Textbook
