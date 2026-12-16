-- @tg: implements:: [[openspec:lh-workspace#Kernel reduction is measured]]
-- @tg: verifies:: [[openspec:lh-workspace#Kernel reduction is measured#Evaluation facts inside a WpD term are timed]]
import LHL
import Common.Measure

/-!
S3, second half: `rfl` closes `evalExpr` premises of `WpD` rules over a *symbolic* state `σ`
(M3 relies on this: the proof layer never states the value, `rfl` computes it).
-/

open LHL LHL.WP

set_option Elab.async false

namespace LambdaHoare.Spikes.S3

def incr : Cmd := "i" ::= V "i" + 1

/-- `incr` ten times. -/
def incr10 : Cmd := incr ;; incr ;; incr ;; incr ;; incr ;; incr ;; incr ;; incr ;; incr ;; incr

#measure "wp_lassign_symbolic" in
theorem wp_incr (F : ProcTable) (Γ : Contracts) (σ : State) :
    WpD F Γ incr (fun e => e = .ok (σ.updLocal "i" (σ.loc "i" + 1))) σ :=
  WpD.lassign (v := σ.loc "i" + 1) rfl rfl

/-- Each step: the `evalExpr` premise by `rfl` over the symbolic intermediate state. -/
theorem step (F : ProcTable) (Γ : Contracts) (Q : Exit → Prop) (τ : State)
    (h : Q (.ok (τ.updLocal "i" (τ.loc "i" + 1)))) : WpD F Γ incr Q τ :=
  WpD.lassign (v := τ.loc "i" + 1) rfl h

#measure "wp_lassign_seq10_symbolic" in
theorem wp_incr10 (F : ProcTable) (Γ : Contracts) (σ : State) :
    WpD F Γ incr10 (fun _ => True) σ :=
  WpD.seq (fun _ => True) (WpD.lassign (v := σ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.seq (fun _ => True) (WpD.lassign (v := τ.loc "i" + 1) rfl trivial) fun τ _ =>
  WpD.lassign (v := τ.loc "i" + 1) rfl trivial

end LambdaHoare.Spikes.S3
