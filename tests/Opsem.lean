import LambdaHoare.Opsem
import LambdaHoare.Audit
import LambdaHoare.ArmCheck
import LHL.Examples.Vcgen
import Lemmas
import Specs
import arrayMax
import factProg
import clampProg
import searchProg

/-! # `lh_opsem` on the M3 programs

Each theorem is `LHL.Holds spec prog`, LHL's semantic statement, stated with LHL's names and the
program and spec under test only, and proved by `lh_opsem` from the same certificates as the other
methods: `SafeD` terms built by M3's WP clauses, turned into `LHL.Safe` by `safe_of` (induction on
`LHL.BigStep`), with nothing outside the opsem arm's scope.

A theorem holds of the program under LHL's semantics; "not refuted" by M2 is not this. -/

namespace LambdaHoare.Tests.Opsem

open LHL LHL.Examples

/-- No certificate: the program has no loop and no call. -/
theorem svSafe_opsem_ok : LHL.Holds safetySpec svSafe := by
  lh_opsem

-- @tg: verifies:: [[openspec:lh-opsem#lh_opsem proves LHL.Holds#The four programs in opsem]]
/-- One loop, LHL's own VCGen invariant; the exit's `∀ v ∈ a, v ≤ m` by `using`. -/
theorem arrayMax_opsem_ok : LHL.Holds arrayMaxSpec arrayMax := by
  lh_opsem cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-opsem#Recursive calls by contract in opsem#factProg in opsem]]
/-- A recursive procedure by its contract, through `procHolds_of_bodies`. -/
theorem factProg_opsem_ok : LHL.Holds factMainSpec factProg := by
  lh_opsem cert:=LambdaHoare.Certs.factProg.cert using
    first
    | (apply LambdaHoare.Lemmas.factorial_zero_of <;> omega)
    | (apply LambdaHoare.Lemmas.factorial_step; omega)

/-- A call by contract, closed by the fixed list. -/
theorem clampProg_opsem_ok : LHL.Holds clampMainSpec clampProg := by
  lh_opsem cert:=LambdaHoare.Certs.clampProg.cert

/-- A loop in a callee, under its contract. -/
theorem searchProg_opsem_ok : LHL.Holds LambdaHoare.Specs.searchSpec searchProg := by
  lh_opsem cert:=LambdaHoare.Certs.searchProg.cert using
    first
    | grind [List.mem_iff_getElem?, List.getElem?_eq_getElem]
    | (split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])

/-! ## The rules the terms use -/

-- @tg: verifies:: [[openspec:lh-opsem#Opsem sequence and loop rules#arrayMax loop in opsem]]
/-- info: LambdaHoare.Opsem.SafeD.whileDo: 1 -/
#guard_msgs in #lh_count arrayMax_opsem_ok LambdaHoare.Opsem.SafeD.whileDo

/-- info: LambdaHoare.Opsem.holds_of_specs: 1 -/
#guard_msgs in #lh_count factProg_opsem_ok LambdaHoare.Opsem.holds_of_specs

/-! ## BigStep wins

`SafeD.store` requires the index in bounds because `BigStep.store_oob` (`LHL/Core.lean:452`) makes
an out-of-bounds store a fault: a store rule without the bound would derive `Safe` of this command,
which is false. -/

-- @tg: verifies:: [[openspec:lh-opsem#Safe rules by BigStep inversion#BigStep wins on disagreement]]
/-- A store to index 0 of an empty array is not safe, whatever the postcondition. -/
theorem store_oob_unsafe (F : ProcTable) (σ : State) (Q : Exit → Prop)
    (h : σ.glob.arrs ⟨"a"⟩ = []) :
    ¬ LHL.Safe F (.store ⟨"a"⟩ (.lit 0) (.lit 0)) σ Q := by
  intro hs
  obtain ⟨_, he, _⟩ := hs _ (BigStep.store_oob rfl rfl (by simp [h]))
  cases he

/-! ## The scope -/

-- @tg: verifies:: [[openspec:lh-opsem#Opsem proofs stay inside the opsem scope#Rule library imports only the scope]]
open Lean in
/-- info: LambdaHoare.Opsem.Rules imports [LHL.Opsem.Scope] -/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LambdaHoare.Opsem.Rules | throwError "not imported"
  -- `Init` is the prelude every file imports implicitly
  let imps := env.header.moduleData[idx.toNat]!.imports.map (·.module) |>.filter (· != `Init)
  logInfo m!"LambdaHoare.Opsem.Rules imports {imps.toList}"

end LambdaHoare.Tests.Opsem
