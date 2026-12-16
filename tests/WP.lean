import LHL.WP.WPHelpers
import LambdaHoare.WP
import Lemmas
import Specs
import arrayMax
import factProg
import clampProg
import searchProg

/-! # `lh_wp` on the M3 programs

Each theorem is `LHL.WP.ProgramProvable spec prog`, stated with LHL's names and the program and
spec under test only, and proved by `lh_wp`: the `WpD` terms are built in ELPI from the
certificate (`certs/`), the residual goals closed by the fixed list and, where the program needs
it, the `using` tactic (reported in `bench/results/M3.json`).  `LHL.WP.WPHelpers` is imported first:
the equation and `simp` lemmas both arms realize then belong to the wp arm's module, as in a
submission LHL's `lhl-check` grades (docs/proof-layer.md#arm-imports).

A theorem holds of the program under LHL's semantics; "not refuted" by M2 is not this. -/

namespace LambdaHoare.Tests.WP

open LHL LHL.Examples

-- @tg: verifies:: [[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable]]
/-- No contract, no loop: `havoc; assume; assign; assert`. -/
theorem svSafe_wp_ok : LHL.WP.ProgramProvable safetySpec svSafe := by
  lh_wp

-- @tg: verifies:: [[openspec:lh-wp#WP loops from certificate invariants]]
/-- One loop, LHL's own VCGen invariant; the exit's `∀ v ∈ a, v ≤ m` by `using`. -/
theorem arrayMax_wp_ok : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  lh_wp cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-wp#WP calls by contract]]
/-- A recursive procedure by its contract; `factorial`'s equations by `using`. -/
theorem factProg_wp_ok : LHL.WP.ProgramProvable factMainSpec factProg := by
  lh_wp cert:=LambdaHoare.Certs.factProg.cert using
    first
    | (apply LambdaHoare.Lemmas.factorial_zero_of <;> omega)
    | (apply LambdaHoare.Lemmas.factorial_step; omega)

/-- A call by contract, closed by the fixed list. -/
theorem clampProg_wp_ok : LHL.WP.ProgramProvable clampMainSpec clampProg := by
  lh_wp cert:=LambdaHoare.Certs.clampProg.cert

/-- A loop in a callee, under its contract (`findSpec`, `tests/Specs.lean`). -/
theorem searchProg_wp_ok : LHL.WP.ProgramProvable LambdaHoare.Specs.searchSpec searchProg := by
  lh_wp cert:=LambdaHoare.Certs.searchProg.cert using
    first
    | grind [List.mem_iff_getElem?, List.getElem?_eq_getElem]
    | (split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-proof-layer#Proofs stay inside their arm]]
/-- info: ok wp LambdaHoare.Tests.WP.svSafe_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.svSafe_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.arrayMax_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.arrayMax_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.factProg_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.factProg_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.clampProg_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.clampProg_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.searchProg_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.searchProg_wp_ok

end LambdaHoare.Tests.WP
