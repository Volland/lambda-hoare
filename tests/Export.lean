import LambdaHoare
import LHL.Bench.Textbook.ArrayMaxB
import LHL.Bench.Textbook.Clamp
import LHL.Bench.Textbook.ArraySum
import textbook.arraySum

/-! M5: `lh_export` round trips.  Each export re-elaborates its region under the template's header
in a fresh `lean` process and checks `#print axioms` there (only `propext`, `Classical.choice`,
`Quot.sound` pass); the checks below look at the region written to `out`. -/

namespace LambdaHoare.Tests.Export

open Lean Elab Command Term Meta

/-- `#lh_region_has "file" "text"`: the exported region contains `text`. -/
elab "#lh_region_has " p:str s:str : command => do
  let t ← IO.FS.readFile p.getString
  unless (t.splitOn s.getString).length > 1 do
    throwError "{p.getString} does not contain {s.getString}"

/-- `#lh_region_lacks "file" "text"`: the exported region does not contain `text`. -/
elab "#lh_region_lacks " p:str s:str : command => do
  let t ← IO.FS.readFile p.getString
  if (t.splitOn s.getString).length > 1 then
    throwError "{p.getString} contains {s.getString}"

/-- `#lh_export_fails "text" : T := by tac`: elaborating `tac` against `T` fails with an error
    containing `text`. -/
elab "#lh_export_fails " s:str " : " ty:term " := " "by " tac:tacticSeq : command => liftTermElabM do
  let t ← elabType ty
  let ok ← try
      let _ ← withoutErrToSorry do
        let e ← elabTermEnsuringType (← `(by $tac)) t
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      pure true
    catch e =>
      let msg ← e.toMessageData.toString
      unless (msg.splitOn s.getString).length > 1 do
        throwError "failed, but not with {s.getString}: {msg}"
      pure false
  if ok then throwError "expected a failure containing {s.getString}"

open LHL LHL.Vcgen LHL.Bench.Textbook

/-- `arrayMaxB`'s loop invariant (the driver adds the frame `σ.glob = σ₀.glob`). -/
def arrayMaxB_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → a[k]?.getD 0 ≤ σ.loc "m") ∧ σ.loc "m" ∈ a

def arrayMaxB.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [arrayMaxB_inv] })]

set_option lh.export.quiet true
-- the region checks below read files the theorems above write: elaborate in order
set_option Elab.async false

-- @tg: verifies:: [[openspec:lh-bench#Proof export within the arm scope#Hoare export of arrayMaxB]]
set_option maxHeartbeats 4000000 in
theorem arrayMaxB_ok : LHL.Hoare.ProgramProvable ArrayMaxB.spec ArrayMaxB.program := by
  lh_export template:=".lake/packages/LHL/tasks/textbook/hoare/arrayMaxB.lean"
      out:=".lake/lh_export/arrayMaxB.hoare.region.lean"
    lh_hoare cert:=arrayMaxB.cert using
      refine ⟨by assumption, fun v hv => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      grind [List.getElem?_eq_getElem]

#lh_region_has ".lake/lh_export/arrayMaxB.hoare.region.lean" "LHL.Hoare.seq_bw (R := "
#lh_region_has ".lake/lh_export/arrayMaxB.hoare.region.lean" "theorem arrayMaxB_ok"

-- @tg: verifies:: [[openspec:lh-bench#Proof export within the arm scope#Region that does not re-elaborate]]
set_option lh.export.inject "break-refine" in
#lh_export_fails "does not elaborate under" : LHL.WP.ProgramProvable Clamp.spec Clamp.program := by
  lh_export template:=".lake/packages/LHL/tasks/textbook/wp/clamp.lean"
      out:=".lake/lh_export/clamp.wp.broken.lean"
    lh_wp

-- @tg: verifies:: [[openspec:lh-bench#Export stays inside the arm closure#Helper outside the closure is inlined]]
theorem clamp_ok : LHL.Hoare.ProgramProvable Clamp.spec Clamp.program := by
  lh_export template:=".lake/packages/LHL/tasks/textbook/hoare/clamp.lean"
      out:=".lake/lh_export/clamp.hoare.region.lean"
    lh_hoare

#lh_region_has ".lake/lh_export/clamp.hoare.region.lean" "def lhDestructHyps"
#lh_region_lacks ".lake/lh_export/clamp.hoare.region.lean" "LambdaHoare"

-- @tg: verifies:: [[openspec:lh-bench#Export stays inside the arm closure#Forbidden constant refused]]
set_option lh.export.inject "forbidden:LHL.BigStep.seq_ok" in
#lh_export_fails "the proof reaches LHL.BigStep, forbidden in the wp arm" :
    LHL.WP.ProgramProvable Clamp.spec Clamp.program := by
  lh_export template:=".lake/packages/LHL/tasks/textbook/wp/clamp.lean"
      out:=".lake/lh_export/clamp.wp.forbidden.lean"
    lh_wp

-- @tg: verifies:: [[openspec:lh-bench#Export stays inside the arm closure#Exported proof is axiom-clean]]
set_option maxHeartbeats 4000000 in
theorem arraySum_ok : LHL.Vcgen.ProgramProvable ArraySum.spec ArraySum.program := by
  lh_export template:=".lake/packages/LHL/tasks/textbook/vcgen/arraySum.lean"
      out:=".lake/lh_export/arraySum.vcgen.region.lean"
    lh_vcgen cert:=LambdaHoare.Certs.Textbook.arraySum.cert using
      rw [show (σw1.loc ⟨"i"⟩ + 1).toNat = (σw1.loc ⟨"i"⟩).toNat + 1 by omega, List.take_add_one,
        List.sum_append, ← inv1_4]
      have hi : (σw1.loc ⟨"i"⟩).toNat < (σ₀.glob.arrs ⟨"a"⟩).length := by omega
      simp [List.getElem?_eq_getElem hi]

#lh_region_lacks ".lake/lh_export/arraySum.vcgen.region.lean" "LambdaHoare"

end LambdaHoare.Tests.Export
