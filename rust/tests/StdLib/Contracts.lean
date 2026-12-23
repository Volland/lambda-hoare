import LambdaHoareRust.Proof.Plan
import LambdaHoareRust.Std.Report
import r4_fixtures.Image.push2
import r4_fixtures.Image.unwrap_it
import r4_fixtures.Image.expect_it
import r4_fixtures.Image.all

/-! R4's contract library: what the contracts say, that they are satisfiable, how paths map to them,
and proofs of functions that call `std` through them. -/

open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

namespace LambdaHoare.Rust.Std

-- @tg: verifies:: [[openspec:rs-std-contracts#Assumed contract library#Vec::push contract]]
/-- `Vec.push`: the vector behind `&mut self` grows by `x` at the end, and the result is unit. -/
example {t : Ity} {l : Num} {es x : Val} {r : Ret} {o : Val}
    (h : (Vec.push t).post (vlist [.v_mborrow l (.v_array es), x]) r o) (hl : isList es = true)
    (hn : (es.len + 1) * 2 * Vec.bytes t < 2 ^ 63) :
    r = .r_val unit ∧ ∃ es', o = vlist [.v_array es'] ∧ toList es' = toList es ++ [x] :=
  Vec.push_post h hl hn
example : Ity → Val → Ret → Val → Bool := Vec.push.check
example (t : Ity) (a : Val) (r : Ret) (o : Val) :
    Vec.push.check t a r o = true ↔ ((Vec.push t).pre a → (Vec.push t).post a r o) :=
  Vec.push.check_iff t a r o

-- @tg: verifies:: [[openspec:rs-std-contracts#Assumed contract library#Option::unwrap contract]]
/-- `Option.unwrap` may be called exactly on `Some v` (variant 1), and returns `v`. -/
example (a : Val) : Option.unwrap.pre a ↔ ∃ v, a = vlist [.v_adt (.s .z) (vlist [v])] :=
  Option.unwrap_pre a
example {v : Val} {r : Ret} {o : Val}
    (h : Option.unwrap.post (vlist [.v_adt (.s .z) (vlist [v])]) r o) : r = .r_val v :=
  (Option.unwrap_post h).1

-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are satisfiable#push is satisfiable]]
/-- Every call `Vec.push.pre` admits has an allowed outcome: the longer vector. -/
example (t : Ity) (l : Num) (es x : Val) (hl : isList es = true) (hn : (es.len + 1) * 2 * Vec.bytes t < 2 ^ 63) :
    (Vec.push t).post (vlist [.v_mborrow l (.v_array es), x]) (.r_val unit)
      (vlist [.v_array (vlist (toList es ++ [x]))]) := by
  intro v o' h
  have : Vec.pushF t (vlist [.v_mborrow l (.v_array es), x]) = some (unit,
      vlist [.v_array (vlist (toList es ++ [x]))]) := by
    show (if _ then _ else _) = _; rw [ite_eq_left ⟨hl, hn⟩]
  rw [this] at h; cases h; exact ⟨rfl, rfl⟩
/-- info: 'LambdaHoare.Rust.Std.Vec.push_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Vec.push_sat

/-- A draft contract no answer meets. -/
def Vec.pop_bad : Contract where
  pre _ := True
  post _ _ _ := False
-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are satisfiable#Unsatisfiable contract is rejected]]
/-- error: contract Vec.pop_bad has no _sat theorem -/
#guard_msgs in example : ExtContract := ext_table% [15 ↦ Vec.pop_bad]

end LambdaHoare.Rust.Std

namespace LambdaHoare.Rust.Out.r4_fixtures

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Every path the library covers maps to a contract with its `_sat` theorem. -/
def all.ext : ExtContract := std_ext% all.opaques

@[reducible] def push2.spec : Spec where
  pre args := ArgsTy args [.mut (.slice (.int .u32))] ∧
    (match args with
     | [.mut (.v_array es)] => Std.isList es = true ∧ (es.len + 1) * 2 * Std.Vec.bytes .u32 < 2 ^ 63
     | _ => False)
  post args _ fs := match args, fs with
    | [.mut (.v_array es)], [some (.v_array es')] =>
        Std.toList es' = Std.toList es ++ [.v_int .u32 (Std.ofNat 32 2)]
    | _, _ => False
def push2.ext : ExtContract := std_ext% push2.opaques
/-- `push2` appends `2`, for a vector of any length whose doubled size fits `isize::MAX` bytes, given the contract of `Vec::push`. -/
theorem push2_holds : FnHolds push2.ext push2.table push2.id push2.spec := by lh_rs_wp
-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms#Axiom audit of a case-study theorem]]
/-- info: 'LambdaHoare.Rust.Out.r4_fixtures.push2_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms push2_holds

-- @tg: verifies:: [[openspec:rs-std-contracts#Assumption report#Assumptions of push2]]
/-- info: assumed: LambdaHoare.Rust.Std.Vec.push u32 (alloc::vec::Vec::<u32>::push, rustc nightly-2026-11-25) -/
#guard_msgs in #lh_rs_assumptions push2_holds

@[reducible] def unwrap_it.spec : Spec where
  pre args := ArgsTy args [.val (.adt [List.nil, [.int .u32]])] ∧
    (match args with
     | [.val (.v_adt (.s .z) (.v_cons (.v_int .u32 _) .v_nil))] => True
     | _ => False)
  post args r _ := match args with
    | [.val (.v_adt _ (.v_cons v .v_nil))] => r = v
    | _ => False
/-- `unwrap_it` returns the value inside, and does not panic on `Some`. -/
theorem unwrap_it_holds :
    FnHolds (std_ext% unwrap_it.opaques) unwrap_it.table unwrap_it.id unwrap_it.spec := by lh_rs_wp

-- @tg: verifies:: [[openspec:rs-std-contracts#Path mapping#Missing contract is reported]]
/-- error: no assumed contract for core::option::Option::<T>::expect (called in r4_fixtures::expect_it at src/lib.rs:20:4); add one to rust/LambdaHoareRust/Std/ — see rust/docs/std.md#adding -/
#guard_msgs in example : FnHolds (fun _ => none) expect_it.table expect_it.id
    ⟨fun _ => True, fun _ _ _ => True⟩ := by lh_rs_wp
/-- error: no assumed contract for core::option::Option::<T>::expect (called in r4_fixtures::expect_it at src/lib.rs:20:4); add one to rust/LambdaHoareRust/Std/ — see rust/docs/std.md#adding -/
#guard_msgs in example : ExtContract := std_ext% expect_it.opaques

end LambdaHoare.Rust.Out.r4_fixtures
