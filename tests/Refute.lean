import RefuteCheck

/-! `lh_refute` on LHL's four refutable examples (M2). Each theorem is a kernel-checked term of
`LHL.Interp.not_holds_of_runRefutes`; `tests/Axioms.lean` lists their axioms. -/

namespace LambdaHoare.Test.Refute

-- @tg: verifies:: [[openspec:lh-refute#Refutation through the verified interpreter#svBug refuted]]
-- @tg: verifies:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening#svBug's minimal havoc choice]]
/--
info: lh_refute? proof term:
LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := [99]) (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩) (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h) (by decide)
-/
#guard_msgs in
theorem svBug_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug := by
  lh_refute?

-- @tg: verifies:: [[openspec:lh-refute#Refutation through the verified interpreter#divProg and noValProg refuted by a fault]]
/--
info: lh_refute? proof term:
LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩) (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h) (by decide)
-/
#guard_msgs in
theorem divProg_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.divProg := by
  lh_refute?

theorem noValProg_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.noValProg := by
  lh_refute

-- @tg: verifies:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening#arrayMaxBuggy's minimal entry]]
-- @tg: verifies:: [[openspec:lh-refute#Postcondition witness#Decidable postcondition]]
/--
info: lh_refute? proof term:
LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := ⟨⟨LHL.upd (fun _ => 0) "n" (1), LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) (bad := fun e => @decide (¬ LHL.Spec.post LHL.Examples.arrayMaxSpec ⟨⟨LHL.upd (fun _ => 0) "n" (1), LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩ e) (by dsimp only [LHL.Examples.arrayMaxSpec]; infer_instance)) rfl (by refine ⟨_, _, rfl, fun ga => ?_⟩; by_cases h0 : ga = "a"; (subst h0; rfl); simp [LHL.Examples.arrayMaxBuggy, LHL.Examples.arrayMax, LHL.Examples.arrayMaxBody, LHL.findSize, LHL.upd, h0, Ne.symm h0]) (by dsimp only [LHL.Examples.arrayMaxSpec]; decide) (fun _ hb => @of_decide_eq_true _ (by dsimp only [LHL.Examples.arrayMaxSpec]; infer_instance) hb) (by decide)
-/
#guard_msgs in
theorem arrayMaxBuggy_not_ok :
    ¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy := by
  lh_refute?

-- @tg: verifies:: [[openspec:lh-refute#Precondition filtering#Pre filters arrayMaxBuggy's candidates in ELPI]]
#lh_expect_ok ["pre: decided in ELPI", "\"filtered_pre\":3"] :
    ¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy by
  lh_refute (trace := true)

end LambdaHoare.Test.Refute
