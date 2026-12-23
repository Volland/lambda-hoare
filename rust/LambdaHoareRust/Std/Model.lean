import LambdaHoareRust.ExecFn
import LambdaHoareRust.Proof.Arith
import LambdaHoareRust.Std.Computes

/-!
Model helpers shared by the assumed `std` contracts (R4): list values as Lean lists, integers
from numbers. Reviewed with the contracts, since their meaning rests on these definitions.
-/

namespace LambdaHoare.Rust.Std
open LambdaHoare.Rust.Llbc

/-- A list value: `v_cons` cells ending in `v_nil`. -/
def isList : Val → Bool
  | .v_nil => true
  | .v_cons _ vs => isList vs
  | _ => false

@[simp] theorem isList_vlist : ∀ xs, isList (vlist xs) = true
  | [] => rfl
  | _ :: xs => isList_vlist xs
theorem vlist_toList : ∀ v, isList v = true → vlist (toList v) = v
  | .v_nil, _ => rfl
  | .v_cons x vs, h => by show Val.v_cons x (vlist (toList vs)) = _; rw [vlist_toList vs h]

/-- `n` in `w` bits, least significant first. -/
def ofNat : Nat → Nat → Bits
  | 0, _ => .bnil
  | w + 1, n => .bc (if n % 2 = 0 then .k0 else .k1) (ofNat w (n / 2))
theorem ofNat_len : ∀ w n, (ofNat w n).len = w
  | 0, _ => rfl
  | w + 1, n => by simp [ofNat, ofNat_len w]
theorem ofNat_toNat : ∀ w n, n < 2 ^ w → (ofNat w n).toNat = n
  | 0, n, h => by simp at h; simp [ofNat, h]
  | w + 1, n, h => by
    have ih := ofNat_toNat w (n / 2) (by rw [Nat.pow_succ] at h; omega)
    by_cases h2 : n % 2 = 0 <;> simp [ofNat, h2, ih] <;> omega

/-- Whether an integer type is signed. -/
def signed : Ity → Bool
  | .i8 | .i16 | .i32 | .i64 | .i128 | .isize => true
  | _ => false

/-- The number a bit string of type `t` stands for. -/
def ival (t : Ity) (b : Bits) : Int := if signed t then b.toInt else b.toNat
/-- The least and the greatest value of `t`. -/
def tmin (t : Ity) : Int := if signed t then -2 ^ (t.width - 1) else 0
def tmax (t : Ity) : Int := if signed t then 2 ^ (t.width - 1) - 1 else 2 ^ t.width - 1
/-- `i` as a value of type `t`, in two's complement. -/
def int (t : Ity) (i : Int) : Val := .v_int t (ofNat t.width (i % 2 ^ t.width).toNat)

/-- `None` and `Some v`, `Ok v` and `Err e`: variants numbered in declaration order. -/
def none' : Val := .v_adt .z .v_nil
def some' (v : Val) : Val := .v_adt (.s .z) (vlist [v])
def ok (v : Val) : Val := .v_adt .z (vlist [v])
def err (e : Val) : Val := .v_adt (.s .z) (vlist [e])
def unit : Val := .v_adt .z .v_nil

/-- What the event checker decides for a contract: `check` holds exactly when the event respects
`pre → post`. -/
structure Checked (c : Contract) where
  check : Val → Ret → Val → Bool
  check_iff : ∀ a r o, check a r o = true ↔ (c.pre a → c.post a r o)

theorem computes_sat (f : Val → Option (Val × Val)) (a : Val) (h : (computes f).pre a) :
    ∃ r o, (computes f).post a r o := by
  obtain ⟨⟨v, o⟩, hv⟩ := Option.isSome_iff_exists.1 h
  exact ⟨.r_val v, o, fun v' o' h' => by rw [hv] at h'; cases h'; exact ⟨rfl, rfl⟩⟩

/-- The checker of a computing contract: compare with the computed answer. -/
def computes_checked (f : Val → Option (Val × Val)) : Checked (computes f) where
  check a r o := match f a with
    | none => true
    | some (v, o') => decide (r = .r_val v ∧ o = o')
  check_iff a r o := by
    cases h : f a with
    | none => simp [computes, h]
    | some p => obtain ⟨v, o'⟩ := p; simp [computes, h]

end LambdaHoare.Rust.Std
