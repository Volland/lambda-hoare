import Differential.Harness

/-! Fuel is counted as `LHL.Interp.run` counts it: `arrayMax` with `n = 4` at every fuel from 0
to 20 runs out of fuel exactly where `run` does, with the same outcome otherwise. -/

namespace LambdaHoare.Test

-- names are literals: reflection reads string literals only
def fuelSweep : List Case := [
  { name := "arrayMax/fuel 0", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 0 },
  { name := "arrayMax/fuel 1", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 1 },
  { name := "arrayMax/fuel 2", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 2 },
  { name := "arrayMax/fuel 3", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 3 },
  { name := "arrayMax/fuel 4", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 4 },
  { name := "arrayMax/fuel 5", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 5 },
  { name := "arrayMax/fuel 6", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 6 },
  { name := "arrayMax/fuel 7", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 7 },
  { name := "arrayMax/fuel 8", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 8 },
  { name := "arrayMax/fuel 9", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 9 },
  { name := "arrayMax/fuel 10", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 10 },
  { name := "arrayMax/fuel 11", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 11 },
  { name := "arrayMax/fuel 12", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 12 },
  { name := "arrayMax/fuel 13", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 13 },
  { name := "arrayMax/fuel 14", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 14 },
  { name := "arrayMax/fuel 15", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 15 },
  { name := "arrayMax/fuel 16", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 16 },
  { name := "arrayMax/fuel 17", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 17 },
  { name := "arrayMax/fuel 18", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 18 },
  { name := "arrayMax/fuel 19", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 19 },
  { name := "arrayMax/fuel 20", prog := LHL.Examples.arrayMax, globals := [("n", 4)],
    arrays := [("a", [3, 9, -2, 9])], fuel := 20 } ]

-- @tg: verifies:: [[openspec:lh-exec#Big-step mirror with fuel#Fuel runs out where run's does]]
/--
info: differential: 21/21 agree
deterministic: 21/21
-/
#guard_msgs (substring := true) in
#lh_diff fuelSweep

end LambdaHoare.Test
