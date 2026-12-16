import LambdaHoare

/-! `#lh_run` golden tests (Run command, Big-step mirror, Havoc choices). -/

-- @tg: verifies:: [[openspec:lh-exec#Run command#arrayMaxBuggy on its counterexample]]
/--
info: done ok
oracle left: []
n = 1
a = [-1]
m = 0
i = 1
-/
#guard_msgs in
#lh_run LHL.Examples.arrayMaxBuggy (globals := [("n", 1)]) (arrays := [("a", [-1])]) (fuel := 10)

-- @tg: verifies:: [[openspec:lh-exec#Run command#Array padded to its declared size]]
/--
info: done ok
oracle left: []
n = 3
a = [4, 0, 0]
m = 4
i = 3
-/
#guard_msgs in
#lh_run LHL.Examples.arrayMax (globals := [("n", 3)]) (arrays := [("a", [4])])

-- @tg: verifies:: [[openspec:lh-exec#Run command#Out of fuel is reported with the fuel]]
/-- info: out_of_fuel after fuel 3 -/
#guard_msgs in
#lh_run LHL.Examples.arrayMax (globals := [("n", 4)]) (fuel := 3)

-- @tg: verifies:: [[openspec:lh-exec#Big-step mirror with fuel#Fault propagates through a call]]
/--
info: done error noReturnValue
oracle left: []
-/
#guard_msgs in
#lh_run LHL.Examples.noValProg (fuel := 10)

-- @tg: verifies:: [[openspec:lh-exec#Big-step mirror with fuel#Return without a value ends main]]
/--
info: done ret
oracle left: []
n = 3
found = 1
a = [5, 0, 7]
j = 1
-/
#guard_msgs in
#lh_run LHL.Examples.searchProg (globals := [("n", 3)]) (arrays := [("a", [5, 0, 7])]) (fuel := 20)

-- @tg: verifies:: [[openspec:lh-exec#Big-step mirror with fuel#False assume blocks]]
/-- info: blocked -/
#guard_msgs in
#lh_run LHL.Examples.vacuousProg (fuel := 10)

-- @tg: verifies:: [[openspec:lh-exec#Havoc choices#Oracle drives svBug]]
/--
info: done error assertionFailed
oracle left: []
-/
#guard_msgs in
#lh_run LHL.Examples.svBug (havoc := [50]) (fuel := 10)

/--
info: done ok
oracle left: []
x = 0
y = 0
-/
#guard_msgs in
#lh_run LHL.Examples.svBug (fuel := 10)
