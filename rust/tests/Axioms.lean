import LambdaHoareRust
import S6.Llbc
import Semantics
import Translate.Specs
import Proof.Examples
import Proof.Loops
import Proof.Facts
import Proof.Errors
import StdLib.Contracts
import StdLib.Shared
import Adler32
import Adler2
import NoAxioms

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

-- R1c: totality (rust/LambdaHoareRust/Totality.lean and the layers under Total/).
/-- info: 'LambdaHoare.Rust.Llbc.sat_some' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.sat_some
/-- info: 'LambdaHoare.Rust.Llbc.Sat.imp' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Sat.imp
/-- info: 'LambdaHoare.Rust.Llbc.Fa?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Fa?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bnot?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bnot?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Band?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Band?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bor?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bor?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bxor?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bxor?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ity_sg?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ity_sg?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bitn?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bitn?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Cmpb?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Mkres?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Mkres?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Sovf_add?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Sovf_add?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Sovf_sub?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Sovf_sub?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Nplus?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nplus?_sat
/-- info: 'LambdaHoare.Rust.Llbc.W8?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W8?_sat
/-- info: 'LambdaHoare.Rust.Llbc.W16?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W16?_sat
/-- info: 'LambdaHoare.Rust.Llbc.W32?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W32?_sat
/-- info: 'LambdaHoare.Rust.Llbc.W64?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W64?_sat
/-- info: 'LambdaHoare.Rust.Llbc.W128?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W128?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ity_w?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ity_w?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Zeros?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Zeros?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Zlike?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Zlike?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Olike?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Olike?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Notb?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Notb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Iszero?_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Iszero?_or
/-- info: 'LambdaHoare.Rust.Llbc.Addc?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Addc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Andb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Andb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Orb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Orb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Xorb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Xorb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Msb?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Msb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Unsnoc?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Unsnoc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Snoc?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Snoc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Shl1?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shl1?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Shr1?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shr1?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Neg2?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Neg2?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bdec?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bdec?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Cmpu?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpu?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Flipmsb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Flipmsb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Cmpi?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpi?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Mkres?_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Mkres?_len
/-- info: 'LambdaHoare.Rust.Llbc.Iadd?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Iadd?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Isub?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Isub?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Umul_acc?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Umul_acc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Umul?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Umul?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Absb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Absb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ismin?_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ismin?_or
/-- info: 'LambdaHoare.Rust.Llbc.Smag?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Smag?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Imul?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Imul?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Udv_step?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Udv_step?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Udv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Udv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Udiv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Udiv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Sfix?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Sfix?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Divovf?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Divovf?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Idiv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Idiv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Nlt?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nlt?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Nlt.lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nlt.lt
/-- info: 'LambdaHoare.Rust.Llbc.Nge?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nge?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Nge.ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nge.ge
/-- info: 'LambdaHoare.Rust.Llbc.Nne?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nne?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bval?_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bval?_or
/-- info: 'LambdaHoare.Rust.Llbc.Bigbits.big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bigbits.big
/-- info: 'LambdaHoare.Rust.Llbc.Shln?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shln?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Shrn?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shrn?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Fill?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Fill?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Resize?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Resize?_sat
/-- info: 'LambdaHoare.Rust.Llbc.N2b?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.N2b?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Minq?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Minq?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Lowk?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Lowk?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ity_lg?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ity_lg?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ityne?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ityne?_sat
/-- info: 'LambdaHoare.Rust.Llbc.decEq_false' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.decEq_false
/-- info: 'LambdaHoare.Rust.Llbc.decEq_true' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.decEq_true
/-- info: 'LambdaHoare.Rust.Llbc.Num.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Num.size
/-- info: 'LambdaHoare.Rust.Llbc.Bits.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bits.size
/-- info: 'LambdaHoare.Rust.Llbc.Ity.size' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ity.size
/-- info: 'LambdaHoare.Rust.Llbc.Bit.size' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bit.size
/-- info: 'LambdaHoare.Rust.Llbc.Ity.width_le' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ity.width_le
/-- info: 'LambdaHoare.Rust.Llbc.intOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.intOk
/-- info: 'LambdaHoare.Rust.Llbc.boolOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.boolOk
/-- info: 'LambdaHoare.Rust.Llbc.Ovm?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ovm?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Zdiv?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Zdiv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Arith?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Arith?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Shdo?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shdo?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Shok?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shok?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Shift?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shift?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bitw?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bitw?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bitb?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bitb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Cmpres?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpres?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bclass?_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bclass?_eq
/-- info: 'LambdaHoare.Rust.Llbc.Bin2?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bin2?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Kdn?_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kdn?_eq
/-- info: 'LambdaHoare.Rust.Llbc.Kne?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kne?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Kout2?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kout2?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Kout3?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kout3?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Kout4?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kout4?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Kind?_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Kind?_eq
/-- info: 'LambdaHoare.Rust.Llbc.Scal?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Scal?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Binv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Binv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Unv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Unv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Veqs?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Veqs?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Val.loans_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.loans_le
/-- info: 'LambdaHoare.Rust.Llbc.Frs.loans_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Frs.loans_le
/-- info: 'LambdaHoare.Rust.Llbc.St.loans_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.St.loans_le
/-- info: 'LambdaHoare.Rust.Llbc.Nsmem?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Nsmem?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Acct.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Acct.frame
/-- info: 'LambdaHoare.Rust.Llbc.Acct.none' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Acct.none
/-- info: 'LambdaHoare.Rust.Llbc.Acct.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Acct.mono
/-- info: 'LambdaHoare.Rust.Llbc.Acct.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Acct.refl
/-- info: 'LambdaHoare.Rust.Llbc.Tv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Tv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Tf?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Tf?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ts?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ts?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ts?_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ts?_put
/-- info: 'LambdaHoare.Rust.Llbc.Rel?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Rel?_sat
/-- info: 'LambdaHoare.Rust.Llbc.End_loan?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.End_loan?_sat
/-- info: 'LambdaHoare.Rust.Llbc.End_shared_loan?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.End_shared_loan?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Val.size_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.size_pos
/-- info: 'LambdaHoare.Rust.Llbc.Rpath.size_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Rpath.size_pos
/-- info: 'LambdaHoare.Rust.Llbc.Num.size_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Num.size_pos
/-- info: 'LambdaHoare.Rust.Llbc.index_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.index_step
/-- info: 'LambdaHoare.Rust.Llbc.Vst.Le.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vst.Le.mono
/-- info: 'LambdaHoare.Rust.Llbc.Vat?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vat?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vatn?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vatn?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vatb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vatb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vset?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vset?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vsetn?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vsetn?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vsetb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vsetb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Obs.Le.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Obs.Le.mono
/-- info: 'LambdaHoare.Rust.Llbc.Dob?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Dob?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Obst?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Obst?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Obstn?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Obstn?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Obstb?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Obstb?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Strip?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Strip?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vlen?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vlen?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Vres.Post.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vres.Post.mono
/-- info: 'LambdaHoare.Rust.Llbc.Vrk?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Vrk?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Rdloc?_shr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Rdloc?_shr
/-- info: 'LambdaHoare.Rust.Llbc.Lenk?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Lenk?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Rdloc?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Rdloc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Rpsnoc?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Rpsnoc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Loc.size_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Loc.size_pos
/-- info: 'LambdaHoare.Rust.Llbc.Lext?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Lext?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Dstep?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Dstep?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Dshr?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Dshr?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Lderef?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Lderef?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Lidx?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Lidx?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Place.size_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Place.size_pos
/-- info: 'LambdaHoare.Rust.Llbc.Locate?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Locate?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Ares2.Post.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ares2.Post.mono
/-- info: 'LambdaHoare.Rust.Llbc.Acc?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Acc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Setloc?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Setloc?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Write?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Write?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Res.Post.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Res.Post.mono
/-- info: 'LambdaHoare.Rust.Llbc.Eval_op?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Eval_op?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Eval_ops?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Eval_ops?_sat
/-- info: 'LambdaHoare.Rust.Llbc.rvSize_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.rvSize_eq
/-- info: 'LambdaHoare.Rust.Llbc.rvSize_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.rvSize_mul
/-- info: 'LambdaHoare.Rust.Llbc.rvSize_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.rvSize_lin
/-- info: 'LambdaHoare.Rust.Llbc.Reps?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Reps?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Bresk?_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bresk?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Eval_rv?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Eval_rv?_sat
/-- info: 'LambdaHoare.Rust.Llbc.eval_operand_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.eval_operand_total
-- @tg: verifies:: [[openspec:rs-semantics#Totality of expression judgments#Totality theorems exist and are axiom-clean]]
/-- info: 'LambdaHoare.Rust.Llbc.eval_rvalue_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.eval_rvalue_total
/-- info: 'LambdaHoare.Rust.Llbc.read_place_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.read_place_total
/-- info: 'LambdaHoare.Rust.Llbc.write_place_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.write_place_total
/-- info: 'LambdaHoare.Rust.Llbc.dob_empty_lender' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.dob_empty_lender
/-- info: 'LambdaHoare.Rust.Llbc.rvSize_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.rvSize_mono
/-- info: 'LambdaHoare.Rust.Llbc.stSize_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.stSize_ge
/-- info: 'LambdaHoare.Rust.Llbc.stSize_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.stSize_mono
/-- info: 'LambdaHoare.Rust.Llbc.stSize_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.stSize_twice
/-- info: 'LambdaHoare.Rust.Llbc.stSize_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.stSize_le
/-- info: 'LambdaHoare.Rust.Llbc.stSize_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.stSize_leaf
/-- info: 'LambdaHoare.Rust.Llbc.stSize_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.stSize_sub
/-- info: 'LambdaHoare.Rust.Llbc.Stmt.depth_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Stmt.depth_pos
/-- info: 'LambdaHoare.Rust.Llbc.Outcome.Post.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Outcome.Post.mono
/-- info: 'LambdaHoare.Rust.Llbc.Outcome.WPost.post' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Outcome.WPost.post
/-- info: 'LambdaHoare.Rust.Llbc.Exec?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Exec?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Swk?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Swk?_sat
/-- info: 'LambdaHoare.Rust.Llbc.Pick?_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Pick?_sat
-- @tg: verifies:: [[openspec:rs-semantics#Exec is total on loop-free code#Loop-free totality is axiom-clean]]
/-- info: 'LambdaHoare.Rust.Llbc.exec?_loopfree_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.exec?_loopfree_total
/-- info: 'LambdaHoare.Rust.Llbc.strayLender_stuck' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.strayLender_stuck
-- @tg: verifies:: [[openspec:rs-semantics#Exec is total on loop-free code#An ill-formed state has no outcome]]
/-- info: 'LambdaHoare.Rust.Llbc.strayLender_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.strayLender_none
/-- info: 'LambdaHoare.Rust.drop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.drop_total

-- R4: the contract library (`_sat`, `check_iff`), the lemmas behind it, and the case studies.
/-- info: 'LambdaHoare.Rust.Llbc.Bit.val_k0' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bit.val_k0
/-- info: 'LambdaHoare.Rust.Llbc.Bit.val_k1' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bit.val_k1
/-- info: 'LambdaHoare.Rust.Llbc.Bits.len_bnil' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bits.len_bnil
/-- info: 'LambdaHoare.Rust.Llbc.Bits.len_bc' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bits.len_bc
/-- info: 'LambdaHoare.Rust.Llbc.Bits.toNat_bnil' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bits.toNat_bnil
/-- info: 'LambdaHoare.Rust.Llbc.Bits.toNat_bc' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bits.toNat_bc
/-- info: 'LambdaHoare.Rust.Llbc.Bit.val_le' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Bit.val_le
/-- info: 'LambdaHoare.Rust.Llbc.Fa.spec' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Fa.spec
/-- info: 'LambdaHoare.Rust.Llbc.Addc.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Addc.spec
/-- info: 'LambdaHoare.Rust.Llbc.iadd_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.iadd_u
/-- info: 'LambdaHoare.Rust.Llbc.addo_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.addo_u
/-- info: 'LambdaHoare.Rust.Llbc.two_mul_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.two_mul_lt
/-- info: 'LambdaHoare.Rust.Llbc.Zeros.spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Zeros.spec
/-- info: 'LambdaHoare.Rust.Llbc.Zlike.spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Zlike.spec
/-- info: 'LambdaHoare.Rust.Llbc.W8.spec' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W8.spec
/-- info: 'LambdaHoare.Rust.Llbc.W16.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W16.spec
/-- info: 'LambdaHoare.Rust.Llbc.W32.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W32.spec
/-- info: 'LambdaHoare.Rust.Llbc.W128.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.W128.spec
/-- info: 'LambdaHoare.Rust.Llbc.Tv.plainInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Tv.plainInt
/-- info: 'LambdaHoare.Rust.Llbc.Tv.plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Tv.plain
/-- info: 'LambdaHoare.Rust.Llbc.Dob.plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Dob.plain
/-- info: 'LambdaHoare.Rust.Llbc.Val.AllTy.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Val.AllTy.push
/-- info: 'LambdaHoare.Rust.Llbc.Cmpu.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpu.lt
/-- info: 'LambdaHoare.Rust.Llbc.Cmpu.eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpu.eq'
/-- info: 'LambdaHoare.Rust.Llbc.Cmpu.gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Cmpu.gt
/-- info: 'LambdaHoare.Rust.Llbc.Andb.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Andb.mask
/-- info: 'LambdaHoare.Rust.Llbc.Orb.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Orb.add
/-- info: 'LambdaHoare.Rust.Llbc.Shr1.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shr1.spec
/-- info: 'LambdaHoare.Rust.Llbc.Shrn.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shrn.spec
/-- info: 'LambdaHoare.Rust.Llbc.Shl1.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shl1.spec
/-- info: 'LambdaHoare.Rust.Llbc.Shln.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Shln.spec
/-- info: 'LambdaHoare.Rust.Llbc.Resize.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Resize.spec
/-- info: 'LambdaHoare.Rust.Llbc.mul_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.mul_step
/-- info: 'LambdaHoare.Rust.Llbc.Umul_acc.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Umul_acc.spec
/-- info: 'LambdaHoare.Rust.Llbc.Umul.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Umul.spec
/-- info: 'LambdaHoare.Rust.Llbc.Ovm.wrap' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Ovm.wrap
/-- info: 'LambdaHoare.Rust.Llbc.Imul.wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Imul.wrap
/-- info: 'LambdaHoare.Rust.Llbc.Iadd.wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Iadd.wrap
/-- info: 'LambdaHoare.Rust.Llbc.Isub.wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Isub.wrap
/-- info: 'LambdaHoare.Rust.Llbc.Opq.answer' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Llbc.Opq.answer
/-- info: 'LambdaHoare.Rust.Std.toList_vlist' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.toList_vlist
/-- info: 'LambdaHoare.Rust.Std.computes_use' does not depend on any axioms -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.computes_use
/-- info: 'LambdaHoare.Rust.Std.isList_vlist' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.isList_vlist
/-- info: 'LambdaHoare.Rust.Std.vlist_toList' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.vlist_toList
/-- info: 'LambdaHoare.Rust.Std.ofNat_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.ofNat_len
/-- info: 'LambdaHoare.Rust.Std.ofNat_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.ofNat_toNat
/-- info: 'LambdaHoare.Rust.Std.computes_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.computes_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.new_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.new_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.new.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.new.check_iff
/-- info: 'LambdaHoare.Rust.Std.Vec.with_capacity_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.with_capacity_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.with_capacity.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.with_capacity.check_iff
/-- info: 'LambdaHoare.Rust.Std.Vec.push_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.push_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.push.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.push.check_iff
/-- info: 'LambdaHoare.Rust.Std.Vec.pop_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.pop_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.pop.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.pop.check_iff
/-- info: 'LambdaHoare.Rust.Std.Vec.push_post' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.push_post
/-- info: 'LambdaHoare.Rust.Std.Option.unwrap_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.unwrap_sat
/-- info: 'LambdaHoare.Rust.Std.Option.unwrap.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.unwrap.check_iff
/-- info: 'LambdaHoare.Rust.Std.Option.unwrap_or_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.unwrap_or_sat
/-- info: 'LambdaHoare.Rust.Std.Option.unwrap_or.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.unwrap_or.check_iff
/-- info: 'LambdaHoare.Rust.Std.Option.ok_or_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.ok_or_sat
/-- info: 'LambdaHoare.Rust.Std.Option.ok_or.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.ok_or.check_iff
/-- info: 'LambdaHoare.Rust.Std.Option.unwrap_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.unwrap_pre
/-- info: 'LambdaHoare.Rust.Std.Option.unwrap_post' depends on axioms: [propext] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.unwrap_post
/-- info: 'LambdaHoare.Rust.Std.Result.unwrap_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.unwrap_sat
/-- info: 'LambdaHoare.Rust.Std.Result.unwrap.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.unwrap.check_iff
/-- info: 'LambdaHoare.Rust.Std.Result.unwrap_or_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.unwrap_or_sat
/-- info: 'LambdaHoare.Rust.Std.Result.unwrap_or.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.unwrap_or.check_iff
/-- info: 'LambdaHoare.Rust.Std.widen_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.widen_sat
/-- info: 'LambdaHoare.Rust.Std.u32_from_u8_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.u32_from_u8_sat
/-- info: 'LambdaHoare.Rust.Std.u32_from_u8.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.u32_from_u8.check_iff
/-- info: 'LambdaHoare.Rust.Std.u32_from_u16_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.u32_from_u16_sat
/-- info: 'LambdaHoare.Rust.Std.u32_from_u16.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.u32_from_u16.check_iff
/-- info: 'LambdaHoare.Rust.Std.checked_add_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.checked_add_sat
/-- info: 'LambdaHoare.Rust.Std.checked_add.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.checked_add.check_iff
/-- info: 'LambdaHoare.Rust.Std.checked_sub_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.checked_sub_sat
/-- info: 'LambdaHoare.Rust.Std.checked_sub.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.checked_sub.check_iff
/-- info: 'LambdaHoare.Rust.Std.checked_mul_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.checked_mul_sat
/-- info: 'LambdaHoare.Rust.Std.checked_mul.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.checked_mul.check_iff
/-- info: 'LambdaHoare.Rust.Std.saturating_add_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.saturating_add_sat
/-- info: 'LambdaHoare.Rust.Std.saturating_add.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.saturating_add.check_iff
/-- info: 'LambdaHoare.Rust.Std.saturating_sub_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.saturating_sub_sat
/-- info: 'LambdaHoare.Rust.Std.saturating_sub.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.saturating_sub.check_iff
/-- info: 'LambdaHoare.Rust.Std.abs_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.abs_sat
/-- info: 'LambdaHoare.Rust.Std.abs.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.abs.check_iff
/-- info: 'LambdaHoare.Rust.Std.Cmp.min_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Cmp.min_sat
/-- info: 'LambdaHoare.Rust.Std.Cmp.min.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Cmp.min.check_iff
/-- info: 'LambdaHoare.Rust.Std.Cmp.max_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Cmp.max_sat
/-- info: 'LambdaHoare.Rust.Std.Cmp.max.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Cmp.max.check_iff
/-- info: 'LambdaHoare.Rust.Std.Vec.len_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.len_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.len.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.len.check_iff
/-- info: 'LambdaHoare.Rust.Std.Vec.is_empty_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.is_empty_sat
/-- info: 'LambdaHoare.Rust.Std.Vec.is_empty.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Vec.is_empty.check_iff
/-- info: 'LambdaHoare.Rust.Std.Option.is_some_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.is_some_sat
/-- info: 'LambdaHoare.Rust.Std.Option.is_some.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.is_some.check_iff
/-- info: 'LambdaHoare.Rust.Std.Option.is_none_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.is_none_sat
/-- info: 'LambdaHoare.Rust.Std.Option.is_none.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Option.is_none.check_iff
/-- info: 'LambdaHoare.Rust.Std.Result.is_ok_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.is_ok_sat
/-- info: 'LambdaHoare.Rust.Std.Result.is_ok.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.is_ok.check_iff
/-- info: 'LambdaHoare.Rust.Std.Result.is_err_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.is_err_sat
/-- info: 'LambdaHoare.Rust.Std.Result.is_err.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Std.Result.is_err.check_iff
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.has_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.r4_fixtures.has_holds
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.n_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.r4_fixtures.n_holds
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.e_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.r4_fixtures.e_holds
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.views_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.r4_fixtures.views_holds
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.push2_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.r4_fixtures.push2_holds
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.unwrap_it_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.r4_fixtures.unwrap_it_holds
/-- info: 'LambdaHoare.Rust.Out.adler32.new_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler32.new_holds
/-- info: 'LambdaHoare.Rust.Out.adler32.from_value_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler32.from_value_holds
/-- info: 'LambdaHoare.Rust.Out.adler32.hash_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler32.hash_holds
/-- info: 'LambdaHoare.Rust.Out.adler32.do1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler32.do1_holds
-- @tg: verifies:: [[openspec:rs-std-contracts#Crate case studies#adler32 update is panic-free and computes one Adler-32 step]]
/-- info: 'LambdaHoare.Rust.Out.adler32.update_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler32.update_holds
/-- info: 'LambdaHoare.Rust.Out.adler32.remove_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler32.remove_holds
/-- info: 'LambdaHoare.Rust.Out.adler2.new_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler2.new_holds
/-- info: 'LambdaHoare.Rust.Out.adler2.default_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler2.default_holds
/-- info: 'LambdaHoare.Rust.Out.adler2.from_checksum_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler2.from_checksum_holds
/-- info: 'LambdaHoare.Rust.Out.adler2.checksum_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LambdaHoare.Rust.Out.adler2.checksum_holds

-- This file declares no axiom either.
/-- info: no axiom declaration -/
#guard_msgs in #lh_rs_no_axioms
