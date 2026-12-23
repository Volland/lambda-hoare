-- A copy of LHL's tasks/textbook/wp/arrayMaxA.lean with the proof `lh_refute?` printed for
-- `arrayMaxA_not_ok` pasted between the task markers (tests/RefuteScope.lean prints the same
-- term). The `_ok` theorem of the template (`sorry`) is left out: arrayMaxA is a negative task.
-- Only the template's imports: the printed term needs nothing from λHoare.
import LHL.WP.WPHelpers
import LHL.Bench.Textbook.ArrayMaxA

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL LHL.Bench.Textbook

-- !task @start
-- @tg: verifies:: [[openspec:lh-refute#Refutations stay in every arm's scope#A refutation splices into a WP task template]]
theorem arrayMaxA_not_ok : ¬ Holds ArrayMaxA.spec ArrayMaxA.program := by
  exact LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩)) (bad := fun e => @decide _ (by (try dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax]); infer_instance : Decidable (¬ LHL.Spec.post LHL.Bench.Textbook.ArrayMaxA.spec (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) e))) rfl (by refine ⟨_, _, rfl, fun ga => ?_⟩; by_cases h0 : ga = "a"; (subst h0; first | rfl | decide); simp [LHL.Bench.Textbook.ArrayMaxA.program, LHL.findSize, LHL.upd, h0, Ne.symm h0]) (by first | trivial | decide | (dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax]; decide) | (simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> decide) | (simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd]; done) | (simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> omega)) (fun e h => @of_decide_eq_true _ (by (try dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax]); infer_instance : Decidable (¬ LHL.Spec.post LHL.Bench.Textbook.ArrayMaxA.spec (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) e)) h) (by decide +kernel)
-- !task @end

end LHL.Task
