import LHLConc.RG
import LHLConc.RG.Tactic
import LHLConc.RG.Program
import LHL.WP.WPHelpers

/-!
# Region code for rely-guarantee proofs

The closer `lh_rg_close_core` and the derived rules `lh_rg` uses (`LambdaHoare/Conc/RG.lean`).
`lh_rg_export` copies the text between the `@region` markers into every exported conc-rg task
region, so a graded proof runs exactly this code. It imports only what LHL's conc-rg scope
imports, and declares nothing `partial` or `unsafe`.
-/

namespace LambdaHoare.Region

-- @region begin
section RGRules
open LHL LHL.Conc LHL.Conc.RG

variable {Gh : Type} {F : ProcTable} {Γ : RGTable Gh} {Rl Gu : Act Gh}
  {P Q I : GAssn Gh} {R : Option Int → GAssn Gh}

/-- `Triple.ite` with the branch preconditions `P ∧ b` and `P ∧ ¬b` (stable when `b` reads
    only locals). -/
theorem ite_dflt {b : BExpr} {C₁ C₂ : CCmd} (hP : Stable Rl P)
    (hb : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv)
    (h₁ : Triple F Γ Rl Gu (fun g σ => P g σ ∧ evalBExpr b σ = .ok true) C₁ Q R)
    (h₂ : Triple F Γ Rl Gu (fun g σ => P g σ ∧ evalBExpr b σ = .ok false) C₂ Q R) :
    Triple F Γ Rl Gu P (.ite b C₁ C₂) Q R :=
  Triple.ite hP (fun g σ hp => by
    obtain ⟨bv, hv⟩ := hb g σ hp
    exact ⟨bv, hv, fun h => ⟨hp, h ▸ hv⟩, fun h => ⟨hp, h ▸ hv⟩⟩) h₁ h₂

/-- `Triple.whileDo` with the body precondition `I ∧ b` and the exit `I ∧ ¬b → Q`. -/
theorem while_dflt {b : BExpr} {C : CCmd} (hI : Stable Rl I)
    (hb : ∀ g σ, I g σ → ∃ bv, evalBExpr b σ = .ok bv)
    (hex : ∀ g σ, I g σ → evalBExpr b σ = .ok false → Q g σ)
    (hc : Triple F Γ Rl Gu (fun g σ => I g σ ∧ evalBExpr b σ = .ok true) C I R) :
    Triple F Γ Rl Gu I (.whileDo b C) Q R :=
  Triple.whileDo hI (fun g σ hi => by
    obtain ⟨bv, hv⟩ := hb g σ hi
    exact ⟨bv, hv, fun h => ⟨hi, h ▸ hv⟩, fun h => hex g σ hi (h ▸ hv)⟩) hc

/-- The weakest precondition of `gx := e` for `Q`, the ghost moving by `gh`. -/
def wpG (Gu : Act Gh) (gh : Gh → State → Gh) (gx : GVar) (e : Expr) (Q : GAssn Gh) : GAssn Gh :=
  fun g σ => ∃ v, evalExpr e σ = .ok v ∧
    Guar Gu g σ (gh g σ) (σ.updGVar gx v) ∧ Q (gh g σ) (σ.updGVar gx v)

/-- The weakest precondition of `x := e` for `Q`, the ghost moving by `gh`. -/
def wpL (Gu : Act Gh) (gh : Gh → State → Gh) (x : Var) (e : Expr) (Q : GAssn Gh) : GAssn Gh :=
  fun g σ => ∃ v, evalExpr e σ = .ok v ∧
    Guar Gu g σ (gh g σ) (σ.updLocal x v) ∧ Q (gh g σ) (σ.updLocal x v)

/-- `Triple.gassign` at its weakest precondition: a `seq` before it needs no cut. -/
theorem gassign_wp {gx : GVar} {e : Expr} (gh : Gh → State → Gh)
    (hP : Stable Rl (wpG Gu gh gx e Q)) :
    Triple F Γ Rl Gu (wpG Gu gh gx e Q) (.basic (.gassign gx e)) Q R :=
  Triple.gassign hP fun g σ ⟨v, hv, hg, hq⟩ => ⟨v, hv, gh g σ, hg, hq⟩

/-- `Triple.lassign` at its weakest precondition. -/
theorem lassign_wp {x : Var} {e : Expr} (gh : Gh → State → Gh)
    (hP : Stable Rl (wpL Gu gh x e Q)) :
    Triple F Γ Rl Gu (wpL Gu gh x e Q) (.basic (.lassign x e)) Q R :=
  Triple.lassign hP fun g σ ⟨v, hv, hg, hq⟩ => ⟨v, hv, gh g σ, hg, hq⟩

/-- `Triple.skip` at its weakest precondition. -/
theorem skip_wp (hP : Stable Rl Q) : Triple F Γ Rl Gu Q (.basic .skip) Q R :=
  Triple.skip hP fun _ _ h => h

end RGRules

/-- The closer's fixed part: order on actions, the identity guarantee, stability by LHL's
    lemmas, then `simp` with the state views and the given definitions unfolded, then `omega`. -/
syntax "lh_rg_close_core" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
open LHL LHL.Conc LHL.Conc.RG in
macro_rules
  | `(tactic| lh_rg_close_core $[[$ls,*]]?) => do
    let ls : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) :=
      match ls with | some l => l.getElems | none => #[]
    `(tactic| first
      | done | trivial | assumption
      | exact Stable.bot | exact Stable.const _ | exact Stable.loc
      | exact Act.le_refl _
      | (intro h; simp [Cmd.mayRet] at h; done)
      | (intro h; simp [Cmd.mayRet] at h)
      | (simp only [Act.sup_le_iff, Act.le_inf_iff, Act.bot_le, Act.le_top, Act.le_refl, and_true,
          true_and, and_self]; done)
      | exact Or.inl ⟨rfl, rfl⟩
      | (refine Or.inr ?_; rg_simp [$ls,*]; done)
      | (intros; rg_simp [$ls,*] at *; done)
      | (intros; rg_simp [$ls,*] at *; omega)
      | (intros; simp_all [State.withGlob, State.updLocal, State.updGVar, State.updArr, upd, $ls,*]; done)
      | (intro _ σ _ γ' h hr; rg_simp [$ls,*] at h hr ⊢; simp_all; done)
      | (intros; simp only [$ls,*] at *; simp_all; done)
      | (intros; simp only [$ls,*] at *; simp_all; omega)
      | (refine Or.inr ?_; simp only [$ls,*] at *; simp_all; done)
      | (refine Or.inr ?_; simp only [$ls,*] at *; simp_all; omega))

section RGAtomic
open LHL LHL.Conc LHL.Conc.RG LHL.WP

/-- An atomic body's `AtomicPost` from a `WpD` derivation with no contracts (a body without
    calls): `AtomicPost.of_wp` under the table whose preconditions are all `False`. -/
theorem atomic_of_wpd {Gh : Type} {F : ProcTable} {Gu : Act Gh} {c : Cmd} {Q : GAssn Gh}
    {R : Option Int → GAssn Gh} {g : Gh} {σ : State}
    (d : WpD F (fun _ => (⟨fun _ => False, fun _ _ => True⟩ : Contract)) c (ExitPost Gu Q R g σ) σ) :
    AtomicPost F Gu c Q R g σ :=
  AtomicPost.of_wp (fun _ _ _ _ h => False.elim h) d

/-- `WpD` of a conditional, split on the value of its test. -/
theorem wpd_ite {F : ProcTable} {Γ : Contracts} {Q : Exit → Prop} {σ : State} {b : BExpr}
    {c₁ c₂ : Cmd} {bv : Bool} (hv : evalBExpr b σ = .ok bv) (h₁ : bv = true → WpD F Γ c₁ Q σ)
    (h₂ : bv = false → WpD F Γ c₂ Q σ) : WpD F Γ (.ite b c₁ c₂) Q σ := by
  cases bv
  · exact WpD.ite_false hv (h₂ rfl)
  · exact WpD.ite_true hv (h₁ rfl)

end RGAtomic

/-- `WpD` of a loop-free body, backwards: `seq` with the second part's own `WpD` as middle
    assertion, assignments and tests evaluated by `rfl`. -/
macro "lh_rg_wpd" : tactic => `(tactic| repeat (first
  | (refine LHL.WP.WpD.seq _ ?_ (fun _ h => h))
  | (apply LHL.WP.WpD.gassign; exact rfl)
  | (apply LHL.WP.WpD.lassign; exact rfl)
  | (apply LHL.WP.WpD.store; exact rfl; exact rfl)
  | (apply LHL.WP.WpD.retv; exact rfl)
  | (apply LHL.WP.WpD.assert; exact rfl)
  | apply LHL.WP.WpD.skip
  | apply LHL.WP.WpD.ret
  | (apply wpd_ite; exact rfl; intro hbv; rotate_left; intro hbv; rotate_left)
  | (simp only [LHL.WP.onOk]; done)
  | (simp only [LHL.WP.onOk])))

/-- A compound atomic body (more than one basic command): `AtomicPost` from `lh_rg_wpd`, then
    each exit's ghost move `gh` (the certificate's, or none) and the rest to the closer. -/
macro "lh_rg_atomic_body" gh:term:max : tactic => `(tactic| (
  refine atomic_of_wpd ?_
  lh_rg_wpd
  all_goals (try (simp only [LHL.Conc.RG.ExitPost]; refine ⟨$gh, ?_, ?_⟩))))
-- @region end

end LambdaHoare.Region
