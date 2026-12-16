import LambdaHoareRust
import S6.Llbc

/-! Track B theorems and their axioms (only `propext`, `Classical.choice`, `Quot.sound`). -/

-- @tg: verifies:: [[openspec:lh-workspace#LF export of an LLBC fragment#S6 theorems are axiom-clean]]
/-- info: 'reset_some' does not depend on any axioms -/
#guard_msgs in #print axioms reset_some
/-- info: 'reset_never_panics' depends on axioms: [propext] -/
#guard_msgs in #print axioms reset_never_panics

-- @tg: verifies:: [[openspec:lh-workspace#Rust sub-package skeleton#Track A builds without Rust]]
-- The Rust Lake package builds with Lake alone and sees Track A's namespace.
/-- info: LambdaHoare.lhlRev : String -/
#guard_msgs in #check LambdaHoare.lhlRev
