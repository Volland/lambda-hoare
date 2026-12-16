import LHL.Hoare.HoareHelpers
import LambdaHoare.Hoare
import Lemmas
import Specs
import arrayMax
import factProg
import clampProg
import searchProg

/-! # `lh_hoare` on the M3 programs

Each theorem is `LHL.Hoare.ProgramProvable spec prog`, stated with LHL's names and the program and
spec under test only, and proved by `lh_hoare`: the `HoareP` derivations are built in ELPI from the
certificate (`certs/`), the residual goals closed by the fixed list and, where the program needs
it, the `using` tactic (reported in `bench/results/M3.json`).  `LHL.Hoare.HoareHelpers` is imported first:
the equation and `simp` lemmas both arms realize then belong to the hoare arm's module, as in a
submission LHL's `lhl-check` grades (docs/proof-layer.md#arm-imports).

A theorem holds of the program under LHL's semantics; "not refuted" by M2 is not this. -/

namespace LambdaHoare.Tests.Hoare

open LHL LHL.Examples

-- @tg: verifies:: [[openspec:lh-hoare#lh_hoare proves LHL.Hoare.ProgramProvable]]
/-- No contract, no loop: `havoc; assume; assign; assert`. -/
theorem svSafe_hoare_ok : LHL.Hoare.ProgramProvable safetySpec svSafe := by
  lh_hoare

-- @tg: verifies:: [[openspec:lh-hoare#Hoare loops from certificate invariants]]
/-- One loop, LHL's own VCGen invariant; the exit's `∀ v ∈ a, v ≤ m` by `using`. -/
theorem arrayMax_hoare_ok : LHL.Hoare.ProgramProvable arrayMaxSpec arrayMax := by
  lh_hoare cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-hoare#Hoare conditionals by weakest precondition]]
/-- A recursive procedure by its contract; `factorial`'s equations by `using`. -/
theorem factProg_hoare_ok : LHL.Hoare.ProgramProvable factMainSpec factProg := by
  lh_hoare cert:=LambdaHoare.Certs.factProg.cert using
    first
    | (apply LambdaHoare.Lemmas.factorial_zero_of <;> omega)
    | (apply LambdaHoare.Lemmas.factorial_step; omega)

/-- A call by contract, closed by the fixed list. -/
theorem clampProg_hoare_ok : LHL.Hoare.ProgramProvable clampMainSpec clampProg := by
  lh_hoare cert:=LambdaHoare.Certs.clampProg.cert

/-- A loop in a callee, under its contract (`findSpec`, `tests/Specs.lean`). -/
theorem searchProg_hoare_ok : LHL.Hoare.ProgramProvable LambdaHoare.Specs.searchSpec searchProg := by
  lh_hoare cert:=LambdaHoare.Certs.searchProg.cert using
    first
    | grind [List.mem_iff_getElem?, List.getElem?_eq_getElem]
    | (split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-proof-layer#Proofs stay inside their arm]]
/-- info: ok hoare LambdaHoare.Tests.Hoare.svSafe_hoare_ok -/
#guard_msgs in #lh_arm_check hoare LambdaHoare.Tests.Hoare.svSafe_hoare_ok
/-- info: ok hoare LambdaHoare.Tests.Hoare.arrayMax_hoare_ok -/
#guard_msgs in #lh_arm_check hoare LambdaHoare.Tests.Hoare.arrayMax_hoare_ok
/-- info: ok hoare LambdaHoare.Tests.Hoare.factProg_hoare_ok -/
#guard_msgs in #lh_arm_check hoare LambdaHoare.Tests.Hoare.factProg_hoare_ok
/-- info: ok hoare LambdaHoare.Tests.Hoare.clampProg_hoare_ok -/
#guard_msgs in #lh_arm_check hoare LambdaHoare.Tests.Hoare.clampProg_hoare_ok
/-- info: ok hoare LambdaHoare.Tests.Hoare.searchProg_hoare_ok -/
#guard_msgs in #lh_arm_check hoare LambdaHoare.Tests.Hoare.searchProg_hoare_ok

end LambdaHoare.Tests.Hoare
