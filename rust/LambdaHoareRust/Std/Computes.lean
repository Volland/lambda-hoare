import LambdaHoareRust.Statement

/-!
Contracts given by a function: most of the assumed `std` contracts compute the answer (R4). In its
own module because `lh_rs_wp` evaluates such a contract at a call's arguments.
-/

namespace LambdaHoare.Rust.Std
open LambdaHoare.Rust.Llbc

/-- The elements of a list value. -/
def toList : Val → List Val
  | .v_cons v vs => v :: toList vs
  | _ => []

@[simp] theorem toList_vlist : ∀ xs, toList (vlist xs) = xs
  | [] => rfl
  | x :: xs => by show x :: toList (vlist xs) = _; rw [toList_vlist xs]

/-- The contract of a function that computes: `f a` is the answer and the new values behind the
`&mut` arguments, `none` where the contract says nothing (the call may panic there). -/
def computes (f : Val → Option (Val × Val)) : Contract where
  pre a := (f a).isSome = true
  post a r o := ∀ v o', f a = some (v, o') → r = .r_val v ∧ o = o'

/-- What a computing contract says of a call whose answer `f` gives. -/
theorem computes_use {f : Val → Option (Val × Val)} {a : Val} {r : Ret} {o v o' : Val}
    (h : (computes f).pre a → (computes f).post a r o) (e : f a = some (v, o')) :
    r = .r_val v ∧ o = o' :=
  h (by show (f a).isSome = true; rw [e]; rfl) v o' e

end LambdaHoare.Rust.Std
