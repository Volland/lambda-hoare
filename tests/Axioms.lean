import LambdaHoare
import S1.Imports
import S2.Derive
import S2.RoundTrip
import S3.Refute
import S4.Unfold
import S3.WpRfl
import Exec.Reify
import Refute
import RefuteTextbook.T1
import RefuteTextbook.T2
import RefuteTextbook.T3
import RefuteTextbook.T4
import RefuteSplice.ArrayMaxA
import Lemmas
import WP
import Hoare
import ArmCheck
import Vcgen
import Opsem
import Cert
import Export
import ConcRefute
import ConcRG
import conc.parallelQuickSort
import conc.gcCoarse

-- @tg: implements:: [[openspec:lh-proof-layer#Axiom-clean proof-layer theorems]] {confidence: partial}
/-!
Every λHoare theorem is listed here with `#print axioms` under `#guard_msgs`: only `propext`,
`Classical.choice` and `Quot.sound` are allowed; never `sorryAx` or `Lean.ofReduceBool`.
-/

-- @tg: verifies:: [[openspec:lh-workspace#Kernel reduction is measured#S3 refutation theorem is axiom-clean]]
/-- info: 'decide_k16_f100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decide_k16_f100
/-- info: 'rfl_k16_f100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rfl_k16_f100
/-- info: 'kernel_k16_f100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kernel_k16_f100
/-- info: 'decide_k1_f10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decide_k1_f10

/-- info: 'LambdaHoare.Spikes.S3.wp_incr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Spikes.S3.wp_incr
/-- info: 'LambdaHoare.Spikes.S3.wp_incr10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Spikes.S3.wp_incr10

/-! ## M1: the execution layer

M1's only theorems are the reified runs of `tests/Exec/Reify.lean`; the execution layer itself
declares no axiom. -/

-- @tg: verifies:: [[openspec:lh-exec#Mirror derivations reify to BigStep terms#svBug's run reifies]]
/-- info: 'exec.svBug_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exec.svBug_run
/-- info: 'exec.search_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exec.search_run

open Lean in
/-- info: no axiom in LambdaHoare.Reflect, LambdaHoare.Exec, LambdaHoare.Run, LambdaHoare.Reify, LambdaHoare.Refute -/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := [`LambdaHoare.Reflect, `LambdaHoare.Exec, `LambdaHoare.Run, `LambdaHoare.Reify,
    `LambdaHoare.Refute]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} not imported"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c matches .axiomInfo _ then throwError "axiom {c.name} declared in {m}"
  logInfo m!"no axiom in {", ".intercalate (mods.map toString)}"

/-! ## M2: refutations

The four LHL examples, the 23 Textbook-83 negatives and the `ArrayMaxA` proof spliced into its
task template. -/

-- @tg: verifies:: [[openspec:lh-refute#Refutation through the verified interpreter#Refutation theorems are axiom-clean]]
/-- info: 'LambdaHoare.Test.Refute.svBug_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Refute.svBug_not_ok
/-- info: 'LambdaHoare.Test.Refute.divProg_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Refute.divProg_not_ok
/-- info: 'LambdaHoare.Test.Refute.noValProg_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Refute.noValProg_not_ok
/-- info: 'LambdaHoare.Test.Refute.arrayMaxBuggy_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Refute.arrayMaxBuggy_not_ok
-- @tg: verifies:: [[openspec:lh-refute#Benchmark refutations#Benchmark refutations are axiom-clean]]
/-- info: 'LambdaHoare.Test.Textbook.absValB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.absValB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.arrayMaxA_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.arrayMaxA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.averageB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.averageB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.binarySearchB_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.binarySearchB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.bubbleSortA_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.bubbleSortA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.bucketizeB_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.bucketizeB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.divModA_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.divModA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.divSafeB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.divSafeB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.gaussSumB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.gaussSumB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.insertionSortA_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.insertionSortA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.isqrtB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.isqrtB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.kadaneB_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.kadaneB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.matElemB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.matElemB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.max3B_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.max3B_not_ok
/-- info: 'LambdaHoare.Test.Textbook.meanPositiveA_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.meanPositiveA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.naiveMatchB_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.naiveMatchB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.nestedCountB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.nestedCountB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.parityLoopB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.parityLoopB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.powFastA_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.powFastA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.reverseInPlaceA_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.reverseInPlaceA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.selectionSortA_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.selectionSortA_not_ok
/-- info: 'LambdaHoare.Test.Textbook.swapIdxB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.swapIdxB_not_ok
/-- info: 'LambdaHoare.Test.Textbook.transposeB_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Textbook.transposeB_not_ok
/-- info: 'LHL.Task.arrayMaxA_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LHL.Task.arrayMaxA_not_ok

/-! ## M3: the proof layer -/

-- @tg: verifies:: [[openspec:lh-proof-layer#Axiom-clean proof-layer theorems#Axioms of the M3 theorems]]
-- @tg: verifies:: [[openspec:lh-proof-layer#ELPI builds the proof term#Built term is axiom-clean]]
/-- info: 'LambdaHoare.Lemmas.factorial_zero_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Lemmas.factorial_zero_of
/-- info: 'LambdaHoare.Lemmas.factorial_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Lemmas.factorial_step
/-- info: 'LambdaHoare.Tests.WP.svSafe_wp_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.svSafe_wp_ok
/-- info: 'LambdaHoare.Tests.WP.arrayMax_wp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.arrayMax_wp_ok
/-- info: 'LambdaHoare.Tests.WP.factProg_wp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.factProg_wp_ok
/-- info: 'LambdaHoare.Tests.WP.clampProg_wp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.clampProg_wp_ok
/-- info: 'LambdaHoare.Tests.WP.searchProg_wp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.searchProg_wp_ok
/-- info: 'LambdaHoare.Tests.WP.chain3_wp_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.chain3_wp_ok
/-- info: 'LambdaHoare.Tests.Hoare.svSafe_hoare_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Hoare.svSafe_hoare_ok
/-- info: 'LambdaHoare.Tests.Hoare.arrayMax_hoare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Hoare.arrayMax_hoare_ok
/-- info: 'LambdaHoare.Tests.Hoare.factProg_hoare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Hoare.factProg_hoare_ok
/-- info: 'LambdaHoare.Tests.Hoare.clampProg_hoare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Hoare.clampProg_hoare_ok
/-- info: 'LambdaHoare.Tests.Hoare.searchProg_hoare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Hoare.searchProg_hoare_ok
/-- info: 'LambdaHoare.Tests.ArmCheck.svSafe_by_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.ArmCheck.svSafe_by_holds
/-- info: 'LambdaHoare.Tests.Cert.arrayMax_other_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Cert.arrayMax_other_spec
/-- info: 'LambdaHoare.Tests.WP.svSafe_assume_regression' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.WP.svSafe_assume_regression
/-- info: 'LambdaHoare.Tests.Cert.arrayMax_none_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Cert.arrayMax_none_cut

/-! ## M4: VCGen and opsem -/

-- @tg: verifies:: [[openspec:lh-vcgen#lh_vcgen proves LHL.Vcgen.ProgramProvable#VCGen theorems are axiom-clean and in the vcgen arm]]
/-- info: 'LambdaHoare.Tests.Vcgen.arrayMax_vcgen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Vcgen.arrayMax_vcgen_ok
/-- info: 'LambdaHoare.Tests.Vcgen.factProg_vcgen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Vcgen.factProg_vcgen_ok
/-- info: 'LambdaHoare.Tests.Vcgen.clampProg_vcgen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Vcgen.clampProg_vcgen_ok
/-- info: 'LambdaHoare.Tests.Vcgen.searchProg_vcgen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Vcgen.searchProg_vcgen_ok
-- @tg: verifies:: [[openspec:lh-opsem#lh_opsem proves LHL.Holds#Opsem theorems are axiom-clean]]
/-- info: 'LambdaHoare.Tests.Opsem.svSafe_opsem_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Opsem.svSafe_opsem_ok
/-- info: 'LambdaHoare.Tests.Opsem.arrayMax_opsem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Opsem.arrayMax_opsem_ok
/-- info: 'LambdaHoare.Tests.Opsem.factProg_opsem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Opsem.factProg_opsem_ok
/-- info: 'LambdaHoare.Tests.Opsem.clampProg_opsem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Opsem.clampProg_opsem_ok
/-- info: 'LambdaHoare.Tests.Opsem.searchProg_opsem_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Opsem.searchProg_opsem_ok
/-- info: 'LambdaHoare.Tests.Opsem.store_oob_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Opsem.store_oob_unsafe

open Lean in
/-- Every public theorem of the opsem rule library and of the VCGen layer, by name. -/
def m4Theorems : CoreM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for m in [`LambdaHoare.Opsem.Rules, `LambdaHoare.Vcgen, `LambdaHoare.Region.Vcgen] do
    let some idx := env.getModuleIdx? m | throwError "module {m} not imported"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c matches .thmInfo _ then
        unless c.name.isInternalDetail || isPrivateName c.name do out := out.push c.name
  return out

open Lean in
/-- info: the public theorems of LambdaHoare.Opsem.Rules, LambdaHoare.Vcgen and LambdaHoare.Region.Vcgen use only propext, Classical.choice, Quot.sound -/
#guard_msgs in
#eval show CoreM Unit from do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in ← m4Theorems do
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "{n} depends on {a}"
  logInfo m!"the public theorems of LambdaHoare.Opsem.Rules, LambdaHoare.Vcgen and LambdaHoare.Region.Vcgen use only propext, Classical.choice, Quot.sound"

-- M5: the λHoare proofs behind the exported regions.  Each region's own theorem is checked
-- by `lh_export` itself, with `#print axioms` after the re-elaborated template.
-- @tg: verifies:: [[openspec:lh-bench#Proof export within the arm scope#Exported arrayMaxB proof is axiom-clean]]
/-- info: 'LambdaHoare.Tests.Export.arrayMaxB_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Export.arrayMaxB_ok
/-- info: 'LambdaHoare.Tests.Export.clamp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Export.clamp_ok
/-- info: 'LambdaHoare.Tests.Export.arraySum_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Tests.Export.arraySum_ok

-- M6: concurrent refutations, `¬ LHL.Conc.CHolds` from a `Reach` chain the kernel replays.
-- @tg: verifies:: [[openspec:lh-conc#Concurrent refutation#Concurrent refutations are axiom-clean]]
/-- info: 'LambdaHoare.Test.Conc.racy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Conc.racy
/-- info: 'LambdaHoare.Test.Conc.pqsOverlap_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Conc.pqsOverlap_not_ok
/-- info: 'LambdaHoare.Test.Conc.gcNoShade_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Conc.gcNoShade_not_ok
/-- info: 'LambdaHoare.Test.Conc.gcSW_not_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.Conc.gcSW_not_ok
/-- info: 'LambdaHoare.Conc.reach_of_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Conc.reach_of_step
/-- info: 'LambdaHoare.Test.ConcRG.disjoint_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.ConcRG.disjoint_ok
/-- info: 'LambdaHoare.Test.ConcRG.locked_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.ConcRG.locked_ok
/-- info: 'LambdaHoare.Test.ConcRG.atomic_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Test.ConcRG.atomic_body
/-- info: 'LambdaHoare.Cert.Conc.parallelQuickSort_rg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Cert.Conc.parallelQuickSort_rg
/-- info: 'LambdaHoare.Cert.Conc.gcCoarse_rg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Cert.Conc.gcCoarse_rg
/-- info: 'LambdaHoare.Region.gassign_wp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Region.gassign_wp
