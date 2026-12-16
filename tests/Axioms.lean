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
import Cert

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
