-- LHL's task template tasks/textbook/wp/arrayMaxA.lean with the proof `lh_refute?` printed
-- spliced between the markers (tests/RefuteScope.lean checks both halves). Imports LHL only.
import LHL.WP.WPHelpers
import LHL.Bench.Textbook.ArrayMaxA

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL LHL.Bench.Textbook

-- !task @start
theorem arrayMaxA_not_ok : ¬ Holds ArrayMaxA.spec ArrayMaxA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := ⟨⟨LHL.upd (fun _ => 0) "n" (1), LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) (bad := fun e => @decide (¬ LHL.Spec.post LHL.Bench.Textbook.ArrayMaxA.spec ⟨⟨LHL.upd (fun _ => 0) "n" (1), LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩ e) (by dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.Bench.Textbook.ArrayMaxA.LenIs]; infer_instance)) rfl (by refine ⟨_, _, rfl, fun ga => ?_⟩; by_cases h0 : ga = "a"; (subst h0; rfl); simp [LHL.Bench.Textbook.ArrayMaxA.program, LHL.Bench.Textbook.ArrayMaxA.mainBody, LHL.findSize, LHL.upd, h0, Ne.symm h0]) (by dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.Bench.Textbook.ArrayMaxA.LenIs]; decide) (fun _ hb => @of_decide_eq_true _ (by dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.Bench.Textbook.ArrayMaxA.LenIs]; infer_instance) hb) (by decide)
-- !task @end

end LHL.Task
