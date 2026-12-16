import LambdaHoare.Vcgen
import LambdaHoare.Audit
import LHL.Examples.Vcgen
import RefuteCheck
import Lemmas
import Specs
import arrayMax
import factProg
import clampProg
import searchProg

/-! # `lh_vcgen` on the M3 programs

Each theorem is `LHL.Vcgen.ProgramProvable spec prog`, LHL's VCGen task statement, stated with
LHL's names and the program and spec under test only, and proved by `lh_vcgen` from the same
certificates as `lh_wp` and `lh_hoare`. ELPI computes each body's conditions with LHL's markers;
Lean checks them against `LHL.Vcgen.vcj` by definitional equality before any proof is built.

A theorem holds of the program under LHL's semantics; "not refuted" by M2 is not this. -/

namespace LambdaHoare.Tests.Vcgen

open LHL LHL.Examples

-- @tg: verifies:: [[openspec:lh-vcgen#lh_vcgen proves LHL.Vcgen.ProgramProvable#The four programs in VCGen]]
/-- One loop with LHL's invariant; the exit's `∀ v ∈ a, v ≤ m` by `using`, as LHL's own
    `arrayMax_vc` (`LHL/Examples/Vcgen.lean:84`). -/
theorem arrayMax_vcgen_ok : LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax := by
  lh_vcgen cert:=LambdaHoare.Certs.arrayMax.cert using
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_3 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this

/-- A recursive procedure by its contract; `factorial`'s equations by `using`. -/
theorem factProg_vcgen_ok : LHL.Vcgen.ProgramProvable factMainSpec factProg := by
  lh_vcgen cert:=LambdaHoare.Certs.factProg.cert using
    refine ⟨_, rfl, ?_⟩
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | (apply LambdaHoare.Lemmas.factorial_zero_of <;> omega)
    | (rw [show x.toNat - 1 = (x - 1).toNat by omega]
       exact LambdaHoare.Lemmas.factorial_step x (by omega))

/-- A call by contract, closed by the fixed list. -/
theorem clampProg_vcgen_ok : LHL.Vcgen.ProgramProvable clampMainSpec clampProg := by
  lh_vcgen cert:=LambdaHoare.Certs.clampProg.cert

/-- A loop in a callee, under its contract (`findSpec`, `tests/Specs.lean`). -/
theorem searchProg_vcgen_ok :
    LHL.Vcgen.ProgramProvable LambdaHoare.Specs.searchSpec searchProg := by
  lh_vcgen cert:=LambdaHoare.Certs.searchProg.cert using
    first
    | grind [List.mem_iff_getElem?, List.getElem?_eq_getElem]
    | (split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])
    | (simp only [LHL.Vcgen.Join, false_or] at *
       obtain ⟨_, rfl⟩ := ‹_ ∧ _›
       simp only [LHL.upd] at *
       split <;> grind [List.mem_iff_getElem?, List.getElem?_eq_getElem])

/-! ## The conditions -/

-- @tg: verifies:: [[openspec:lh-vcgen#ELPI conditions agree with vcj by definitional equality#arrayMax conditions agree]]
/--
trace: [lh.proof] main: the ELPI conditions agree with LHL.Vcgen.vcj
[lh.proof] 7 residual goals: main.assign1.eval, main.while1.entry, main.if1.eval, main.assign3.eval, main.while1.inductive, main.while1.inductive.frame, main.post
-/
#guard_msgs in
example : LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax := by
  set_option trace.lh.proof true in
  set_option lh.discharge false in
  lh_vcgen cert:=LambdaHoare.Certs.arrayMax.cert
  lh_vcgen_close using
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_3 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this

-- A `vcj.whileDo` clause that forgot the `wframe` hypothesis (injected): stopped before any
-- proof, at the marker path where it parts from `LHL/Vcgen/Vcgen.lean:568`.
-- @tg: verifies:: [[openspec:lh-vcgen#ELPI conditions agree with vcj by definitional equality#LHL's vcj wins on disagreement]]
#lh_expect_fail ["lh_vcgen: vc mismatch at main/while1/wframe",
    "disagrees with LHL.Vcgen.vcj (LHL/Vcgen/Vcgen.lean:L516); LHL wins"] :
    LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax by
  set_option lh.vcgen.inject "drop-wframe" in lh_vcgen cert:=LambdaHoare.Certs.arrayMax.cert

-- @tg: verifies:: [[openspec:lh-vcgen#VC goals carry LHL's marker names#arrayMax goal names]]
/--
info: main.assign1.eval, main.while1.entry, main.if1.eval, main.assign3.eval, main.while1.inductive, main.while1.inductive.frame, main.post
-/
#guard_msgs in
example : LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax := by
  set_option lh.discharge false in
  lh_vcgen cert:=LambdaHoare.Certs.arrayMax.cert
  lh_goal_tags
  case main.post =>
    lh_vcgen_close using
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      have := inv1_3 k (by omega)
      rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this
  all_goals lh_vcgen_close

-- @tg: verifies:: [[openspec:lh-vcgen#One certificate for every method#arrayMax certificate shared]]
/--
info: main: loops 1, invariants 1, cuts 0, contract ignored (the goal's spec), inferred: seq 3, conditional 1, leaf 5
intermediate assertions in the certificate: 0
-/
#guard_msgs in #lh_cert_audit LambdaHoare.Certs.arrayMax.cert arrayMax

end LambdaHoare.Tests.Vcgen
