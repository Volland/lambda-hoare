import LambdaHoareRust.Proof.Wp

/-!
Rust certificates (untrusted): the loop invariants a function's proof needs, in the shape of
LHL's `Annots` (`D-R3.3`). An invariant is a proposition over the function's arguments, the state
at the loop's entry and the state at the loop's head; it is written with the view helpers below
and never names the frames' layout. `lh_rs_wp cert := c` frames it: the slots the loop's body
never writes keep their entry values, and the invariant speaks of the others.
-/

namespace LambdaHoare.Rust
open LambdaHoare.Rust.Llbc

/-- Slot `k` of the current frame. -/
def Llbc.St.loc : St → Nat → Option Val
  | .st_mk (.fr_cons vs _) _ _, k => vs.nth k
  | _, _ => none

/-- Element `n` of a list of integers, as a number (0 past the end or on another value). -/
def Llbc.Val.elt (es : Val) (n : Nat) : Nat :=
  match es.nth n with
  | some (.v_int _ b) => b.toNat
  | _ => 0

/-- The sum of the first `n` elements of a list of integers. -/
def Llbc.Val.sumTo (es : Val) : Nat → Nat
  | 0 => 0
  | n + 1 => es.sumTo n + es.elt n

theorem Llbc.Val.sumTo_zero (es : Val) : es.sumTo 0 = 0 := rfl

theorem Llbc.Val.sumTo_succ (es : Val) (n : Nat) : es.sumTo (n + 1) = es.sumTo n + es.elt n :=
  rfl

/-- `elt` of a list cell: the head, then the tail. -/
theorem Llbc.Val.elt_cons_zero (v vs : Val) : (Val.v_cons v vs).elt 0 =
    (match v with | .v_int _ b => b.toNat | _ => 0) := by
  cases v <;> rfl

theorem Llbc.Val.elt_cons_succ (v vs : Val) (n : Nat) :
    (Val.v_cons v vs).elt (n + 1) = vs.elt n := rfl

/-- The sum of the first `n + 1` elements of a cell: its head and the first `n` of its tail. -/
theorem Llbc.Val.sumTo_cons (v vs : Val) (n : Nat) : (Val.v_cons v vs).sumTo (n + 1) =
    (match v with | .v_int _ b => b.toNat | _ => 0) + vs.sumTo n := by
  induction n with
  | zero => simp [Val.sumTo, Val.elt_cons_zero]
  | succ n ih => rw [Val.sumTo_succ, ih, Val.sumTo_succ, Val.elt_cons_succ]; omega

/-- The sum of all the elements of a list is the sum of its first `len` elements. -/
theorem Llbc.Val.sumTo_len (es : Val) : es.sumTo es.len = es.sumNat := by
  induction es with
  | v_cons v vs _ ih =>
    show (Val.v_cons v vs).sumTo (vs.len + 1) = (Val.v_cons v vs).sumNat
    rw [Val.sumTo_cons, ih]
    cases v <;> simp [Val.sumNat]
  | _ => rfl

/-- One more element read from the list: the partial sum moves one step. -/
theorem Llbc.Val.sumTo_step {es : Val} {k k' s s' : Nat} {t : Ity} {x : Bits}
    (hx : es.nth k = some (.v_int t x)) (hs : s = es.sumTo k) (hk : k' = k + 1)
    (hs' : s' = s + x.toNat) : s' = es.sumTo k' := by
  subst hk hs hs'
  rw [Val.sumTo_succ]
  simp [Val.elt, hx]

/-- The first element read from the list: the partial sum of one element. -/
theorem Llbc.Val.sumTo_step0 {es : Val} {k k' s' : Nat} {t : Ity} {x : Bits}
    (hx : es.nth k = some (.v_int t x)) (hk0 : k = 0) (hk : k' = k + 1)
    (hs' : s' = x.toNat) : s' = es.sumTo k' :=
  Val.sumTo_step hx (s := 0) (by subst hk0; rfl) hk (by omega)

/-- A partial sum up to the length is the whole sum: how a loop's sum reaches a postcondition. -/
theorem Llbc.Val.sumNat_of_sumTo {es : Val} {x k : Nat} (h : x = es.sumTo k) (hk : k = es.len) :
    x = es.sumNat := by
  subst hk; rw [h, Val.sumTo_len]

end LambdaHoare.Rust

namespace LambdaHoare.Rust.Proof
open LambdaHoare.Rust LambdaHoare.Rust.Llbc

-- @tg: implements:: [[openspec:rs-proof#Rust certificates]]
/-- A loop invariant: over the arguments, the loop's entry state and the state at its head. -/
abbrev RsInv := List Arg → St → St → Prop

/-- What a certificate gives for one function: the invariants of its loops, numbered in pre-order
as LHL's VCGen numbers them, and the contract under which callers may call it. -/
structure FnAnn where
  invs : List RsInv := []
  contract : Option CallSpec := none

/-- A certificate: the annotations of each function, by its id in the table. -/
abbrev RsAnnots := List (Nat × FnAnn)

/-- Candidate annotations per function, tried in order. -/
abbrev RsCandidates := List (Nat × List FnAnn)

/-- Slot `k` of the current frame holds `v`. -/
def LocalIs (st : St) (k : Nat) (v : Val) : Prop := st.loc k = some v

end LambdaHoare.Rust.Proof
