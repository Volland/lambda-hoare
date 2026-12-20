import LHL.WP.WPHelpers
import LambdaHoare.ArmCheck
import LHL.WP.WPSoundAndComplete
import LHL.Examples.Proofs
import Hoare
import WP

/-! # The arm check catches proofs outside their arm

`#lh_arm_check <arm> thm` walks the constants of `thm`'s value as LHL's `grade/LhlCheck.lean`
does: each must live in the arm's scope (`arms/<arm>.json`) and none may be forbidden. -/

namespace LambdaHoare.Tests.ArmCheck

open LHL LHL.Examples

/-- `ProgramProvable` from `Holds`: through the soundness-and-completeness theorem and the
    big-step proof of `svSafe` (which unfolds `LHL.Safe`).  True, and outside the wp arm. -/
theorem svSafe_by_holds : LHL.WP.ProgramProvable safetySpec svSafe :=
  (LHL.WP.programProvable_iff_holds _ _).mpr
    (svSafe_holds.elim fun proc ⟨hf, h⟩ =>
      ⟨proc, hf, fun σ₀ he hp => (h σ₀ he hp : LHL.Safe svSafe.table proc.body σ₀ _)⟩)

-- @tg: verifies:: [[openspec:lh-proof-layer#Proofs stay inside their arm#Use of Safe is caught]]
/--
info: wp LambdaHoare.Tests.ArmCheck.svSafe_by_holds:
out of scope: LHL.Examples.svSafe_holds (LHL.Examples.Proofs)
out of scope: LHL.WP.programProvable_iff_holds (LHL.WP.WPSoundAndComplete)
forbidden: LHL.Safe (used by LambdaHoare.Tests.ArmCheck.svSafe_by_holds)
forbidden: LHL.Safe (used by LambdaHoare.Tests.ArmCheck.svSafe_by_holds.match_1_1)
-/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.ArmCheck.svSafe_by_holds

-- @tg: verifies:: [[openspec:lh-proof-layer#Residual goals by method#Hoare residuals use no WP helper]]
/-- info: ok hoare LambdaHoare.Tests.Hoare.clampProg_hoare_ok -/
#guard_msgs in #lh_arm_check hoare LambdaHoare.Tests.Hoare.clampProg_hoare_ok

/-! ## Regressions: `lhl-check` wins over the arm check

Every theorem on which `lhl-check` (built in M5) and `#lh_arm_check` disagree is added here, with
`lhl-check`'s verdict, after the constant walk is fixed. None yet. -/

-- @tg: verifies:: [[openspec:lh-proof-layer#Proofs stay inside their arm#lhl-check wins over the arm check]]
/-- info: ok wp LambdaHoare.Tests.WP.svSafe_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.svSafe_wp_ok

end LambdaHoare.Tests.ArmCheck
