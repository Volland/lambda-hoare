import LambdaHoareRust.Proof.Plan
import LambdaHoareRust.Std.Report
import r4_fixtures.Image.has
import r4_fixtures.Image.e
import r4_fixtures.Image.n
import r4_fixtures.Image.views

/-! R1d: contracts that see the value behind a `&` argument, used in proofs of functions that call
`std` on a reference. The theorems are about the images under our semantics. -/

open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof
namespace LambdaHoare.Rust.Out.r4_fixtures
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- Every other function on `&` the library covers, by its path. -/
def views.ext : ExtContract := std_ext% views.opaques
@[reducible] def has.spec : Spec where
  pre args := ArgsTy args [.shr (.adt [List.nil, [.int .u32]])] ∧
    (match args with
     | [.shr (.v_adt .z .v_nil)] => True
     | [.shr (.v_adt (.s .z) (.v_cons (.v_int .u32 _) .v_nil))] => True
     | _ => False)
  post args r _ := match args with
    | [.shr (.v_adt (.s .z) _)] => r = .v_bool .k1
    | _ => r = .v_bool .k0
def has.ext : ExtContract := std_ext% has.opaques
-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts on shared references#is_some in a proof]]
/-- `has` is true exactly for `Some _`, given the contract of `Option::is_some`. -/
theorem has_holds : FnHolds has.ext has.table has.id has.spec := by lh_rs_wp
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.has_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms has_holds
/-- info: assumed: LambdaHoare.Rust.Std.Option.is_some (core::option::Option::<T>::is_some, rustc nightly-2026-11-25) -/
#guard_msgs in #lh_rs_assumptions has_holds
@[reducible] def n.spec : Spec where
  pre args := ArgsTy args [.shr (.slice (.int .u32))] ∧
    (match args with
     | [.shr (.v_array es)] => Std.isList es = true ∧ es.len < 2 ^ 64
     | _ => False)
  post args r _ := match args with
    | [.shr (.v_array es)] => r = .v_int .usize (Std.ofNat 64 es.len)
    | _ => False
/-- `n` returns the length of a vector of any length, given the contract of `Vec::len`. -/
theorem n_holds : FnHolds (std_ext% n.opaques) n.table n.id n.spec := by lh_rs_wp
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.n_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms n_holds
@[reducible] def e.spec : Spec where
  pre args := ArgsTy args [.shr (.slice (.int .u32))] ∧
    (match args with
     | [.shr (.v_array .v_nil)] => True
     | [.shr (.v_array (.v_cons _ _))] => True
     | _ => False)
  post args r _ := match args with
    | [.shr (.v_array .v_nil)] => r = .v_bool .k1
    | _ => r = .v_bool .k0
/-- `e` is true exactly for the empty vector, given the contract of `Vec::is_empty`. -/
theorem e_holds : FnHolds (std_ext% e.opaques) e.table e.id e.spec := by lh_rs_wp
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.e_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e_holds
@[reducible] def views.spec : Spec where
  pre args := ArgsTy args [.shr (.adt [List.nil, [.int .u32]]), .shr (.adt [[.int .u32], [.int .u8]])] ∧
    (match args with
     | [.shr (.v_adt .z .v_nil), .shr (.v_adt .z (.v_cons (.v_int .u32 _) .v_nil))] => True
     | [.shr (.v_adt (.s .z) (.v_cons (.v_int .u32 _) .v_nil)), .shr (.v_adt .z (.v_cons (.v_int .u32 _) .v_nil))] => True
     | [.shr (.v_adt .z .v_nil), .shr (.v_adt (.s .z) (.v_cons (.v_int .u8 _) .v_nil))] => True
     | [.shr (.v_adt (.s .z) (.v_cons (.v_int .u32 _) .v_nil)), .shr (.v_adt (.s .z) (.v_cons (.v_int .u8 _) .v_nil))] => True
     | _ => False)
  post args r _ := match args with
    | [.shr (.v_adt (.s .z) _), .shr (.v_adt .z _)] => r = .v_bool .k0
    | _ => r = .v_bool .k1
/-- `views` is false exactly for `Some _` and `Ok _`, given three contracts on `&`. -/
theorem views_holds : FnHolds views.ext views.table views.id views.spec := by lh_rs_wp
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.views_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms views_holds
end LambdaHoare.Rust.Out.r4_fixtures
