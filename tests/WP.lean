import LHL.WP.WPHelpers
import LambdaHoare.WP
import LambdaHoare.Audit
import LHL.Examples.Vcgen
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

-- @tg: verifies:: [[openspec:lh-proof-layer#ELPI builds the proof term#Loop-free program leaves only arithmetic]]
/-- No contract, no loop: `havoc; assume; assign; assert`. -/
theorem svSafe_wp_ok : LHL.WP.ProgramProvable safetySpec svSafe := by
  lh_wp

-- @tg: verifies:: [[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable#arrayMax]]
/-- One loop, LHL's own VCGen invariant; the exit's `∀ v ∈ a, v ≤ m` by `using`. -/
theorem arrayMax_wp_ok : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  lh_wp cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable#factProg through a recursive contract]]
/-- A recursive procedure by its contract; `factorial`'s equations by `using`. -/
theorem factProg_wp_ok : LHL.WP.ProgramProvable factMainSpec factProg := by
  lh_wp cert:=LambdaHoare.Certs.factProg.cert using
    first
    | (apply LambdaHoare.Lemmas.factorial_zero_of <;> omega)
    | (apply LambdaHoare.Lemmas.factorial_step; omega)

-- @tg: verifies:: [[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable#clampProg and searchProg]]
/-- A call by contract, closed by the fixed list. -/
theorem clampProg_wp_ok : LHL.WP.ProgramProvable clampMainSpec clampProg := by
  lh_wp cert:=LambdaHoare.Certs.clampProg.cert

/-- A loop in a callee, under its contract (`findSpec`, `tests/Specs.lean`). -/
theorem searchProg_wp_ok : LHL.WP.ProgramProvable LambdaHoare.Specs.searchSpec searchProg := by
  lh_wp cert:=LambdaHoare.Certs.searchProg.cert using
    first
    | grind [List.mem_iff_getElem?, List.getElem?_eq_getElem]
    | (split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-wp#WP sequence assertion by unification#Linear term size on a chain of conditionals]]
/-- Three conditionals in sequence, no cut (`LHL/Examples/Vcgen.lean:262`): one inferred
    assertion per `seq`, one residual goal per path. `bench/run_m3.py` measures `chain n`. -/
theorem chain3_wp_ok : LHL.WP.ProgramProvable safetySpec (LHL.Vcgen.Examples.chain 3) := by
  lh_wp

/-- info: term size LambdaHoare.Tests.WP.chain3_wp_ok: dag 4381, tree 446227, rule applications 18 -/
#guard_msgs in #lh_term_size chain3_wp_ok

/-! ## The terms ELPI built

`#lh_count thm c` counts the applications of the rule `c` in the proof of `thm`. -/

-- @tg: verifies:: [[openspec:lh-proof-layer#Assertions are ELPI functions over states#Havoc premise under pi]]
/-- info: LHL.WP.WpD.havocL: 1 -/
#guard_msgs in #lh_count svSafe_wp_ok LHL.WP.WpD.havocL

-- @tg: verifies:: [[openspec:lh-proof-layer#ELPI builds the proof term#Loop-free program leaves only arithmetic]]
/--
trace: [lh.proof] main: inferred 3 WpD.seq — WP/WP.lean:L127 assertions, 0 conditional and 4 leaf preconditions; 3 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: LHL.evalBExpr
[lh.proof] 3 residual goals, 0 not closed; closed by: wp_eval_omega 2, omega 1
-/
#guard_msgs in
set_option trace.lh.proof true in
example : LHL.WP.ProgramProvable safetySpec svSafe := by lh_wp

-- @tg: verifies:: [[openspec:lh-wp#WP loops from certificate invariants#arrayMax loop goals]]
/--
trace: [lh.proof] main.spec ignored: the goal's spec is used
[lh.proof] main: inferred 3 WpD.seq — WP/WP.lean:L127 assertions, 1 conditional and 5 leaf preconditions; 2 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: LHL.evalBExpr
[lh.proof] 7 residual goals, 0 not closed; closed by: omega 3, using 4
-/
#guard_msgs in
set_option trace.lh.proof true in
example : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  lh_wp cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-wp#WP guards split in Lean#clamp's nested conditionals]]
/-- info: LHL.WP.WpD.ite_cases: 2 -/
#guard_msgs in #lh_count clampProg_wp_ok LHL.WP.WpD.ite_cases
/-- info: LHL.WP.WpD.retv: 3 -/
#guard_msgs in #lh_count clampProg_wp_ok LHL.WP.WpD.retv

-- @tg: verifies:: [[openspec:lh-certificates#Contracts from the certificate#factProg recursion by its own contract]]
/-- info: LHL.WP.WpD.lcall_returning: 2 -/
#guard_msgs in #lh_count factProg_wp_ok LHL.WP.WpD.lcall_returning

-- @tg: verifies:: [[openspec:lh-wp#WP calls by contract#clamp call in main]]
/-- info: LHL.WP.WpD.lcall_returning: 1 -/
#guard_msgs in #lh_count clampProg_wp_ok LHL.WP.WpD.lcall_returning
/--
trace: [lh.proof] main.spec ignored: the goal's spec is used
[lh.proof] clamp: inferred 0 WpD.seq — WP/WP.lean:L127 assertions, 2 conditional and 3 leaf preconditions; 3 obligations left to Lean
[lh.proof] main: inferred 1 WpD.seq — WP/WP.lean:L127 assertions, 0 conditional and 2 leaf preconditions; 2 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: none
[lh.proof] 5 residual goals, 0 not closed; closed by: wp_eval_omega 1, omega 4
-/
#guard_msgs in
set_option trace.lh.proof true in
example : LHL.WP.ProgramProvable clampMainSpec clampProg := by
  lh_wp cert:=LambdaHoare.Certs.clampProg.cert

/-! ## Regressions: the kernel wins

A clause whose term `lean.infer` or the kernel rejects is fixed to match LHL's constructor, never
the reverse, and the program that showed it is proved here. Fixed while building M3: the `assume`
clause emitted `WpD.assume` for a guard it could not decide (now `WpD.assume_iff`), and
`Exists.elim` over an evaluation fact needed its motive (`svSafe`, below). -/

-- @tg: verifies:: [[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP#Kernel rejection means the clause is wrong]]
/-- `HAVOC`, then `ASSUME` of a guard over the havocked value. -/
theorem svSafe_assume_regression : LHL.WP.ProgramProvable safetySpec svSafe := by
  lh_wp

/-! ## Arm checks -/

-- @tg: verifies:: [[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable#WP theorems are axiom-clean and in the wp arm]]
/-- info: ok wp LambdaHoare.Tests.WP.svSafe_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.svSafe_wp_ok
-- @tg: verifies:: [[openspec:lh-proof-layer#Proofs stay inside their arm#WP proof of arrayMax is in the wp arm]]
/-- info: ok wp LambdaHoare.Tests.WP.arrayMax_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.arrayMax_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.factProg_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.factProg_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.clampProg_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.clampProg_wp_ok
/-- info: ok wp LambdaHoare.Tests.WP.searchProg_wp_ok -/
#guard_msgs in #lh_arm_check wp LambdaHoare.Tests.WP.searchProg_wp_ok

end LambdaHoare.Tests.WP
