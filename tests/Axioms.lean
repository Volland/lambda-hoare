import LambdaHoare
import S1.Imports
import S2.Derive
import S2.RoundTrip
import S3.Refute
import S4.Unfold
import S3.WpRfl
import Exec.Reify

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
/-- info: no axiom in LambdaHoare.Reflect, LambdaHoare.Exec, LambdaHoare.Run, LambdaHoare.Reify -/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := [`LambdaHoare.Reflect, `LambdaHoare.Exec, `LambdaHoare.Run, `LambdaHoare.Reify]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} not imported"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c matches .axiomInfo _ then throwError "axiom {c.name} declared in {m}"
  logInfo m!"no axiom in {", ".intercalate (mods.map toString)}"
