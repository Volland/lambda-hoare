import LambdaHoare
import S1.Imports
import S2.Derive
import S2.RoundTrip
import S3.Refute
import S4.Unfold
import S3.WpRfl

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
