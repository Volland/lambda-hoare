import Differential.Harness

/-! The 12 example programs of `LHL/Examples/Programs.lean`, three or more input sets each, one
of them the all-zero entry. -/

namespace LambdaHoare.Test
open LHL LHL.Examples

def exampleCases : List Case := [
  { name := "arrayMax", prog := arrayMax },
  { name := "arrayMax", prog := arrayMax, globals := [("n", 3)], arrays := [("a", [4])] },
  { name := "arrayMax", prog := arrayMax, globals := [("n", 4)], arrays := [("a", [3, -9, 7, 7])] },
  { name := "arrayMax", prog := arrayMax, globals := [("n", 4)], fuel := 3 },
  { name := "arrayMaxBuggy", prog := arrayMaxBuggy, fuel := 10 },
  { name := "arrayMaxBuggy", prog := arrayMaxBuggy, globals := [("n", 1)], arrays := [("a", [-1])], fuel := 10 },
  { name := "arrayMaxBuggy", prog := arrayMaxBuggy, globals := [("n", 3)], arrays := [("a", [1, 5, 2])] },
  { name := "svSafe", prog := svSafe },
  { name := "svSafe", prog := svSafe, havoc := [50] },
  { name := "svSafe", prog := svSafe, havoc := [-3, 7], fuel := 5 },
  { name := "svBug", prog := svBug, fuel := 10 },
  { name := "svBug", prog := svBug, havoc := [50], fuel := 10 },
  { name := "svBug", prog := svBug, havoc := [99, 1, 2] },
  { name := "factProg", prog := factProg },
  { name := "factProg", prog := factProg, globals := [("k", 5)] },
  { name := "factProg", prog := factProg, globals := [("k", -2)] },
  { name := "factProg", prog := factProg, globals := [("k", 30)], fuel := 40 },
  { name := "clampProg", prog := clampProg },
  { name := "clampProg", prog := clampProg, havoc := [-500] },
  { name := "clampProg", prog := clampProg, havoc := [1000, 3] },
  { name := "bytesProg", prog := bytesProg },
  { name := "bytesProg", prog := bytesProg, globals := [("buf", 2), ("size", 8)] },
  { name := "bytesProg", prog := bytesProg, globals := [("buf", 0), ("size", 4), ("v", 4294967295)] },
  { name := "counterProg", prog := counterProg },
  { name := "counterProg", prog := counterProg, havoc := [3, 4] },
  { name := "counterProg", prog := counterProg, globals := [("g", 9)], fuel := 4 },
  { name := "searchProg", prog := searchProg },
  { name := "searchProg", prog := searchProg, globals := [("n", 3)], arrays := [("a", [5, 0, 7])], fuel := 20 },
  { name := "searchProg", prog := searchProg, globals := [("n", 3)], arrays := [("a", [5, 1, 7])] },
  { name := "divProg", prog := divProg },
  { name := "divProg", prog := divProg, globals := [("d", 3)] },
  { name := "divProg", prog := divProg, globals := [("d", -7)] },
  { name := "noValProg", prog := noValProg, fuel := 10 },
  { name := "noValProg", prog := noValProg },
  { name := "noValProg", prog := noValProg, fuel := 1 },
  { name := "vacuousProg", prog := vacuousProg, fuel := 10 },
  { name := "vacuousProg", prog := vacuousProg },
  { name := "vacuousProg", prog := vacuousProg, fuel := 0 } ]

#lh_diff exampleCases

end LambdaHoare.Test
