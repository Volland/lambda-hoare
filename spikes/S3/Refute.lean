-- @tg: implements:: [[openspec:lh-workspace#Kernel reduction is measured]]
-- @tg: verifies:: [[openspec:lh-workspace#Kernel reduction is measured#arrayMaxBuggy refutation is timed]]
import LHL
import Common.Measure

/-!
S3: how fast does the kernel close the side condition of `LHL.Interp.not_holds_of_runRefutes`?
Entry state: `n = k`, `a = [-1, …, -1]` (length `k`); the buggy twin answers `0`. Every
variant is measured with `decide`, `rfl` and `decide +kernel` at fuel 10, 100 and 1000.
-/

namespace LambdaHoare.Spikes.S3
open LHL LHL.Examples

def badEntry (k : Nat) : State :=
  ⟨⟨fun _ => k, upd (fun _ => []) "a" (List.replicate k (-1))⟩, fun _ => 0⟩

theorem entry (k : Nat) : IsEntryState arrayMaxBuggy (badEntry k) := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases h : ga = "a"
  · subst h; simp [badEntry, arrayMaxBuggy, arrayMax, findSize, upd, evalExpr]
  · simp [arrayMaxBuggy, arrayMax, findSize, upd, h, Ne.symm h]

theorem pre (k : Nat) (hk : 1 ≤ k) : arrayMaxSpec.pre (badEntry k) := by
  simp [arrayMaxSpec, badEntry, State.gv]; omega

theorem badOk (k : Nat) : ∀ e, decide (e.state.loc "m" ≠ -1) = true → ¬ arrayMaxSpec.post (badEntry k) e := by
  intro e hb hpost
  obtain ⟨-, hmem, -⟩ := hpost
  simp [badEntry, upd, State.arr, State.lv, List.mem_replicate] at hmem hb
  exact hb hmem.2

end LambdaHoare.Spikes.S3

open LHL LHL.Examples LambdaHoare.Spikes.S3

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

-- The macro below expands one variant: `variant name k fuel tactic`.
-- `s3variant_fail`: the run is out of fuel, so `runRefutes` is `false` and the tactic must fail.
macro "s3variant_fail " nm:ident k:num fuel:num tac:tacticSeq : command =>
  `(#measure_fail $(Lean.quote (toString nm.getId)) in
    theorem $nm : ¬ Holds arrayMaxSpec arrayMaxBuggy :=
      Interp.not_holds_of_runRefutes (n := $fuel) (hs := [])
        (bad := fun e => decide (e.state.loc "m" ≠ -1))
        rfl (entry $k) (pre $k (by decide)) (badOk $k) (by $tac))

macro "s3variant " nm:ident k:num fuel:num tac:tacticSeq : command =>
  `(#measure $(Lean.quote (toString nm.getId)) in
    theorem $nm : ¬ Holds arrayMaxSpec arrayMaxBuggy :=
      Interp.not_holds_of_runRefutes (n := $fuel) (hs := [])
        (bad := fun e => decide (e.state.loc "m" ≠ -1))
        rfl (entry $k) (pre $k (by decide)) (badOk $k) (by $tac))

s3variant decide_k1_f10 1 10 decide
s3variant rfl_k1_f10 1 10 rfl
s3variant kernel_k1_f10 1 10 decide +kernel
s3variant decide_k1_f100 1 100 decide
s3variant rfl_k1_f100 1 100 rfl
s3variant kernel_k1_f100 1 100 decide +kernel
s3variant decide_k1_f1000 1 1000 decide
s3variant rfl_k1_f1000 1 1000 rfl
s3variant kernel_k1_f1000 1 1000 decide +kernel
s3variant decide_k4_f10 4 10 decide
s3variant rfl_k4_f10 4 10 rfl
s3variant kernel_k4_f10 4 10 decide +kernel
s3variant decide_k4_f100 4 100 decide
s3variant rfl_k4_f100 4 100 rfl
s3variant kernel_k4_f100 4 100 decide +kernel
s3variant decide_k4_f1000 4 1000 decide
s3variant rfl_k4_f1000 4 1000 rfl
s3variant kernel_k4_f1000 4 1000 decide +kernel
s3variant_fail decide_k16_f10 16 10 decide
s3variant_fail rfl_k16_f10 16 10 rfl
s3variant_fail kernel_k16_f10 16 10 decide +kernel
s3variant decide_k16_f100 16 100 decide
s3variant rfl_k16_f100 16 100 rfl
s3variant kernel_k16_f100 16 100 decide +kernel
s3variant decide_k16_f1000 16 1000 decide
s3variant rfl_k16_f1000 16 1000 rfl
s3variant kernel_k16_f1000 16 1000 decide +kernel
