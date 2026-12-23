import LambdaHoareRust
import S6.Llbc
import Semantics
import Translate.Specs
import Proof.Examples
import Proof.Loops
import Proof.Facts
import Proof.Errors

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
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.get_pre_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.get_pre_iff
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.incr_post_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.incr_post_iff
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.get_or_zero_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.get_or_zero_none

-- R1b: determinism, the interpreter and the statement theorems (rust/LambdaHoareRust/ExecFacts.lean,
-- rust/tests/Semantics.lean).
-- @tg: verifies:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate#Determinism is axiom-clean]]
/-- info: 'LambdaHoare.Rust.Llbc.exec_deterministic' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.exec_deterministic
/-- info: 'LambdaHoare.Rust.Llbc.exec?_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.exec?_sound
/-- info: 'LambdaHoare.Rust.get_in_body' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.get_in_body
/-- info: 'LambdaHoare.Rust.get_in_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.get_in_safe
/-- info: 'LambdaHoare.Rust.break3_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.break3_call
/-- info: 'LambdaHoare.Rust.break3_call_exec' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.break3_call_exec
-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#push2 holds under its contract for every trace]]
/-- info: 'LambdaHoare.Rust.push2_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.push2_holds
/-- info: 'LambdaHoare.Rust.vlist_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.vlist_inj
/-- info: 'LambdaHoare.Rust.Dob.u32s' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Dob.u32s
-- The generated uniqueness lemmas of Det.lean are covered through exec_deterministic above.
/-- info: 'LambdaHoare.Rust.Llbc.Veq.eq' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Veq.eq
/-- info: 'LambdaHoare.Rust.Llbc.Kne.irrefl' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kne.irrefl

-- R3: functions proved by lh_rs_wp (rust/tests/Proof/Examples.lean, rust/tests/Proof/Loops.lean).
-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#Six example functions are proved]]
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.incr_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.incr_holds
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.get_or_zero_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.get_or_zero_holds
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.mid_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.mid_holds
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.get_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.get_holds
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.sum_slice_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.sum_slice_holds
/-- info: 'LambdaHoare.Rust.Out.s5_conformance.max_index_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.s5_conformance.max_index_holds
/-- info: 'LambdaHoare.Rust.Proof.Errors.callG_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Proof.Errors.callG_holds
-- @tg: verifies:: [[openspec:rs-proof#Soundness against the export#Soundness is axiom-clean]]
/-- info: 'LambdaHoare.Rust.Proof.Wp.sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Proof.Wp.sound
/-- info: 'LambdaHoare.Rust.Proof.fnProvable_holds' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Proof.fnProvable_holds

-- R3: the forward lemmas rs_arith adds and the view helpers' lemmas lh_rs_wp closes goals with.
-- @tg: verifies:: [[openspec:rs-proof#Relational premises inverted symbolically#Arithmetic facts are axiom-clean]]
/-- info: 'LambdaHoare.Rust.Llbc.Cmpu.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpu.spec
/-- info: 'LambdaHoare.Rust.Llbc.Cmpi.u' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpi.u
/-- info: 'LambdaHoare.Rust.Llbc.Cmpi.s_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpi.s_spec
/-- info: 'LambdaHoare.Rust.Llbc.Flipmsb.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Flipmsb.spec
/-- info: 'LambdaHoare.Rust.Llbc.iadd_u_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.iadd_u_ok
/-- info: 'LambdaHoare.Rust.Llbc.iadd_u_ovf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.iadd_u_ovf
/-- info: 'LambdaHoare.Rust.Llbc.isub_u_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.isub_u_ok
/-- info: 'LambdaHoare.Rust.Llbc.isub_u_ovf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.isub_u_ovf
/-- info: 'LambdaHoare.Rust.Llbc.Idiv.u_flag' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Idiv.u_flag
/-- info: 'LambdaHoare.Rust.Llbc.Udiv.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Udiv.spec
/-- info: 'LambdaHoare.Rust.Llbc.N2b.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.N2b.spec
/-- info: 'LambdaHoare.Rust.Llbc.Nplus.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nplus.spec
/-- info: 'LambdaHoare.Rust.Llbc.Vlen.spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vlen.spec
/-- info: 'LambdaHoare.Rust.Llbc.Iszero.spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Iszero.spec
/-- info: 'LambdaHoare.Rust.Llbc.Nonzero.spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nonzero.spec
/-- info: 'LambdaHoare.Rust.Llbc.Ity_w.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ity_w.spec
/-- info: 'LambdaHoare.Rust.Llbc.W64.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W64.spec
/-- info: 'LambdaHoare.Rust.Llbc.Bits.toNat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bits.toNat_lt
/-- info: 'LambdaHoare.Rust.Llbc.Strip.plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Strip.plain
/-- info: 'LambdaHoare.Rust.Llbc.Val.AllTy.nth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.AllTy.nth
/-- info: 'LambdaHoare.Rust.Llbc.Vatb.typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vatb.typed
/-- info: 'LambdaHoare.Rust.Llbc.Val.sumTo_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.sumTo_step
/-- info: 'LambdaHoare.Rust.Llbc.Val.sumTo_step0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.sumTo_step0
/-- info: 'LambdaHoare.Rust.Llbc.Val.sumNat_of_sumTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.sumNat_of_sumTo
/-- info: 'LambdaHoare.Rust.Llbc.Val.isMaxTo_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.isMaxTo_one
/-- info: 'LambdaHoare.Rust.Llbc.Val.isMaxTo_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.isMaxTo_keep
/-- info: 'LambdaHoare.Rust.Llbc.Val.isMaxTo_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.isMaxTo_new
/-- info: 'LambdaHoare.Rust.Llbc.Val.isMaxTo_forall_i32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.isMaxTo_forall_i32
/-- info: 'LambdaHoare.Rust.Llbc.Val.isMaxTo_zero_i32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.isMaxTo_zero_i32
