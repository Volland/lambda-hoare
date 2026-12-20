import LambdaHoare

/-!
# `lh_refute` on LHL's example programs

The four refutations of `LHL/Examples/WP.lean:355-398`, now found by search, plus golden tests
of the printed terms. A refutation says the program breaks its spec under LHL's semantics; a
failed search (`tests/RefuteFailures.lean`) says nothing about correctness.
-/

namespace LambdaHoare.Test.Refute
open LHL LHL.Examples

-- @tg: verifies:: [[openspec:lh-refute#Refutation through the verified interpreter#svBug refuted]]
theorem svBug_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug := by lh_refute

-- @tg: verifies:: [[openspec:lh-refute#Refutation through the verified interpreter#divProg and noValProg refuted by a fault]]
theorem divProg_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.divProg := by lh_refute

theorem noValProg_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.noValProg := by lh_refute

-- @tg: verifies:: [[openspec:lh-refute#Postcondition witness#Decidable postcondition]]
theorem arrayMaxBuggy_not_ok :
    ¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy := by lh_refute

/-! ## Golden terms -/

-- @tg: verifies:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening#svBug's minimal havoc choice]]
/--
info: lh_refute trace
  domain:   ints {-3, …, 3} ∪ {99, 100, 101}; array lengths 0..4
  harvested: program {0, 2, 100}, spec {}, BitVec widths none
  pre:      elpi
  post:     decidable
  searched: 8 candidates (0 filtered by pre (elpi), 0 filtered by pre (lean), 3 blocked by assume, 0 out of fuel), fuel ≤ 10000
---
info: LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := [99]) (σ₀ := (⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩)) (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ (by first | trivial | decide | (dsimp only [LHL.Examples.safetySpec]; decide) | (simp [LHL.Examples.safetySpec, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> decide) | (simp [LHL.Examples.safetySpec, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd]; done) | (simp [LHL.Examples.safetySpec, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> omega)) (fun _ h => nomatch h) (by decide +kernel)
---
info: lh_refute: witness tier 0
-/
#guard_msgs in
example : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug := by lh_refute? (trace := true)

-- @tg: verifies:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening#arrayMaxBuggy's minimal entry]]
-- @tg: verifies:: [[openspec:lh-refute#Precondition filtering#Pre filters arrayMaxBuggy's candidates in ELPI]]
/--
info: lh_refute trace
  domain:   ints {-3, …, 3}; array lengths 0..4
  harvested: program {0, 1}, spec {1}, BitVec widths none
  pre:      elpi
  post:     decidable
  searched: 3 candidates (6 filtered by pre (elpi), 0 filtered by pre (lean), 0 blocked by assume, 0 out of fuel), fuel ≤ 10000
---
info: LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩)) (bad := fun e => @decide _ (by (try dsimp only [LHL.Examples.arrayMaxSpec]); infer_instance : Decidable (¬ LHL.Spec.post LHL.Examples.arrayMaxSpec (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) e))) rfl (by refine ⟨_, _, rfl, fun ga => ?_⟩; by_cases h0 : ga = "a"; (subst h0; first | rfl | decide); simp [LHL.Examples.arrayMaxBuggy, LHL.Examples.arrayMax, LHL.findSize, LHL.upd, h0, Ne.symm h0]) (by first | trivial | decide | (dsimp only [LHL.Examples.arrayMaxSpec]; decide) | (simp [LHL.Examples.arrayMaxSpec, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> decide) | (simp [LHL.Examples.arrayMaxSpec, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd]; done) | (simp [LHL.Examples.arrayMaxSpec, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> omega)) (fun e h => @of_decide_eq_true _ (by (try dsimp only [LHL.Examples.arrayMaxSpec]); infer_instance : Decidable (¬ LHL.Spec.post LHL.Examples.arrayMaxSpec (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) e)) h) (by decide +kernel)
---
info: lh_refute: witness tier 1
-/
#guard_msgs in
example : ¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy := by
  lh_refute? (trace := true)

end LambdaHoare.Test.Refute
