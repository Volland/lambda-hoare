import LHL.Hoare.HoareHelpers
import LambdaHoare.Hoare
import LambdaHoare.Audit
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

/-- No contract, no loop: `havoc; assume; assign; assert`. -/
theorem svSafe_hoare_ok : LHL.Hoare.ProgramProvable safetySpec svSafe := by
  lh_hoare

-- @tg: verifies:: [[openspec:lh-hoare#lh_hoare proves LHL.Hoare.ProgramProvable#The four M3 programs]]
-- @tg: verifies:: [[openspec:lh-certificates#Invariants framed as in LHL's VCGen#VCGen invariant reused by Hoare]]
/-- One loop, LHL's own VCGen invariant; the exit's `∀ v ∈ a, v ≤ m` by `using`. -/
theorem arrayMax_hoare_ok : LHL.Hoare.ProgramProvable arrayMaxSpec arrayMax := by
  lh_hoare cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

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

/-! ## The derivations ELPI built -/

-- @tg: verifies:: [[openspec:lh-hoare#Hoare intermediate assertions by unification#Leaf precondition of an assignment]]
/-- info: LHL.Hoare.lassign_bw: 4 -/
#guard_msgs in #lh_count arrayMax_hoare_ok LHL.Hoare.lassign_bw

-- @tg: verifies:: [[openspec:lh-hoare#Hoare conditionals by weakest precondition#searchProg's final conditional]]
/-- info: LHL.Hoare.ite_bw: 2 -/
#guard_msgs in #lh_count searchProg_hoare_ok LHL.Hoare.ite_bw
/-- info: LHL.Hoare.ret_bw: 1 -/
#guard_msgs in #lh_count searchProg_hoare_ok LHL.Hoare.ret_bw

-- @tg: verifies:: [[openspec:lh-proof-layer#Intermediate assertions by higher-order unification#arrayMax sequence assertions inferred]]
/--
trace: [lh.proof] main.spec ignored: the goal's spec is used
[lh.proof] main: inferred 3 HoareP.seq — Hoare/Hoare.lean:L124 assertions, 1 conditional and 5 leaf preconditions; 2 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: LHL.evalBExpr
[lh.proof] 7 residual goals, 0 not closed; closed by: hoare_simp_omega 3, hoare_arith 3, using 1
-/
#guard_msgs in
set_option trace.lh.proof true in
example : LHL.Hoare.ProgramProvable arrayMaxSpec arrayMax := by
  lh_hoare cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-hoare#Hoare loops from certificate invariants#searchFind's short-circuit guard]]
/--
trace: [lh.proof] main.spec ignored: the goal's spec is used
[lh.proof] find: inferred 2 HoareP.seq — Hoare/Hoare.lean:L124 assertions, 1 conditional and 4 leaf preconditions; 1 obligations left to Lean
[lh.proof] main: inferred 2 HoareP.seq — Hoare/Hoare.lean:L124 assertions, 1 conditional and 4 leaf preconditions; 3 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: LHL.evalBExpr
[lh.proof] 8 residual goals, 0 not closed; closed by: hoare_simp_omega 1, hoare_arith 6, using 1
-/
#guard_msgs in
set_option trace.lh.proof true in
example : LHL.Hoare.ProgramProvable LambdaHoare.Specs.searchSpec searchProg := by
  lh_hoare cert:=LambdaHoare.Certs.searchProg.cert using
    first
    | grind [List.mem_iff_getElem?, List.getElem?_eq_getElem]
    | (split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-hoare#Hoare intermediate assertions by unification#Nothing is asked of the certificate between commands]]
/--
info: fact: loops 0, invariants 0, cuts 0, contract returning, inferred: seq 1, conditional 1, leaf 3
main: loops 0, invariants 0, cuts 0, contract ignored (the goal's spec), inferred: seq 1, conditional 0, leaf 2
intermediate assertions in the certificate: 0
-/
#guard_msgs in #lh_cert_audit LambdaHoare.Certs.factProg.cert factProg

/-! ## Arm checks -/

-- @tg: verifies:: [[openspec:lh-hoare#lh_hoare proves LHL.Hoare.ProgramProvable#Hoare theorems are axiom-clean and in the hoare arm]]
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
