import LambdaHoareRust
import S6.Llbc
import Semantics
import Translate.Specs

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

-- @tg: verifies:: [[openspec:rs-semantics#Exported Lean semantics#Export is axiom-free]]
/-- info: 'LambdaHoare.Rust.Llbc.Exec.exec_assign' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Exec.exec_assign

-- R1 certified runs (rust/tests/Certified.lean) and statement-level theorems (Semantics.lean).
/-- info: 'LambdaHoare.Rust.get_oob_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.get_oob_run
/-- info: 'LambdaHoare.Rust.get_in_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.get_in_run
/-- info: 'LambdaHoare.Rust.goz_some7_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.goz_some7_run
/-- info: 'LambdaHoare.Rust.incr_max_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.incr_max_run
/-- info: 'LambdaHoare.Rust.bump_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.bump_run
/-- info: 'LambdaHoare.Rust.push2_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.push2_run
/-- info: 'LambdaHoare.Rust.push2_panic_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.push2_panic_run
/-- info: 'LambdaHoare.Rust.moved_run' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.moved_run
/-- info: 'LambdaHoare.Rust.bump_borrow' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.bump_borrow
/-- info: 'LambdaHoare.Rust.moved_body' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.moved_body
/-- info: 'LambdaHoare.Rust.not_safe_of_fault' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.not_safe_of_fault
/-- info: 'LambdaHoare.Rust.moved_not_safe' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.moved_not_safe
/-- info: 'LambdaHoare.Rust.push2_not_holds_without_contract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.push2_not_holds_without_contract

-- R2: what the generated contracts mean (rust/tests/Translate/Specs.lean).
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.get_pre_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.get_pre_iff
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.incr_post_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.incr_post_iff
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.get_or_zero_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.get_or_zero_none
