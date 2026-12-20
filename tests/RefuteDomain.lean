import LambdaHoare
import LHL.Bench.Textbook.ArrayMaxA

/-!
# The search domain

Golden traces of `lh_refute (trace := true)`: the integers `-3..3`, the harvested program and
spec constants with their neighbours, and the BitVec boundaries of every width the program uses.
-/

namespace LambdaHoare.Test.RefuteDomain
open LHL

-- @tg: verifies:: [[openspec:lh-refute#Search domain with harvested constants#svBug's domain holds the program's constants]]
/--
info: lh_refute trace
  domain:   ints {-3, …, 3} ∪ {99, 100, 101}; array lengths 0..4
  harvested: program {0, 2, 100}, spec {}, BitVec widths none
  pre:      elpi
  post:     decidable
  searched: 8 candidates (0 filtered by pre (elpi), 0 filtered by pre (lean), 3 blocked by assume, 0 out of fuel), fuel ≤ 10000
---
info: lh_refute: witness tier 0
-/
#guard_msgs in
example : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug := by lh_refute (trace := true)

/-- An 8-bit increment of `x`, widened to 32 bits. -/
def bvProg : Program where
  ints := ["x"]
  arrays := []
  procs := [("main", proc [] ["y"]
    ("y" ::= .bvBinop 8 .add (G "x") (.lit 1) ;; "y" ::= .bvCast 32 (V "y")))]
  main := "main"

/-- `y` is never `0`: false at `x = -1`, where the 8-bit sum wraps. -/
def bvSpec : Spec := ⟨fun _ => True, fun _ e => e.state.lv "y" ≠ 0⟩

-- @tg: verifies:: [[openspec:lh-refute#Search domain with harvested constants#BitVec boundaries are added per width]]
/--
info: lh_refute trace
  domain:   ints {-3, …, 3} ∪ {-2147483648, -128, 127, 255, 2147483647, 4294967295}; array lengths 0..4
  harvested: program {1}, spec {0}, BitVec widths {8, 32}
  pre:      elpi
  post:     decidable
  searched: 3 candidates (0 filtered by pre (elpi), 0 filtered by pre (lean), 0 blocked by assume, 0 out of fuel), fuel ≤ 10000
---
info: lh_refute: witness tier 1
-/
#guard_msgs in
example : ¬ LHL.Holds bvSpec bvProg := by lh_refute (trace := true)

-- @tg: verifies:: [[openspec:lh-refute#Search domain with harvested constants#Spec constants are harvested]]
/--
info: lh_refute trace
  domain:   ints {-3, …, 3}; array lengths 0..4
  harvested: program {0, 1}, spec {0, 1}, BitVec widths none
  pre:      elpi
  post:     decidable
  searched: 3 candidates (6 filtered by pre (elpi), 0 filtered by pre (lean), 0 blocked by assume, 0 out of fuel), fuel ≤ 10000
---
info: lh_refute: witness tier 1
-/
#guard_msgs in
example : ¬ LHL.Holds LHL.Bench.Textbook.ArrayMaxA.spec LHL.Bench.Textbook.ArrayMaxA.program := by
  lh_refute (trace := true)

end LambdaHoare.Test.RefuteDomain
