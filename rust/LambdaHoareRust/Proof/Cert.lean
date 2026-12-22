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

/-! The largest element so far (`max_index`): a signed view of an element, and the step lemmas
`lh_rs_wp` closes an invariant's leaves and a post with. -/

/-- Element `n` of a list of integers, as a signed number (0 past the end or on another value). -/
def Llbc.Val.eltI (es : Val) (n : Nat) : Int :=
  match es.nth n with
  | some (.v_int _ b) => b.toInt
  | _ => 0

/-- `m` indexes a largest of the first `k` elements (signed). Irreducible: the tactic's unfolding
keeps it whole, and its lemmas below are how proofs use it. -/
@[irreducible] def Llbc.Val.IsMaxTo (es : Val) (k m : Nat) : Prop :=
  ∀ j, j < k → es.eltI j ≤ es.eltI m

theorem Llbc.Val.isMaxTo_one {es : Val} {k m : Nat} (hk : k = 1) (hm : m = 0) : es.IsMaxTo k m := by
  unfold Val.IsMaxTo; intro j hj; subst hk hm
  have : j = 0 := by omega
  subst this; omega

theorem Llbc.Val.isMaxTo_keep {es : Val} {k k' m : Nat} (h : es.IsMaxTo k m)
    (hle : es.eltI k ≤ es.eltI m) (hk : k' = k + 1) : es.IsMaxTo k' m := by
  unfold Val.IsMaxTo at *; intro j hj; subst hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h j hj
  · exact hle

theorem Llbc.Val.isMaxTo_new {es : Val} {k k' m m' : Nat} (h : es.IsMaxTo k m)
    (hlt : es.eltI m < es.eltI k) (hk : k' = k + 1) (hm : m' = k) : es.IsMaxTo k' m' := by
  unfold Val.IsMaxTo at *; intro j hj; subst hk hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · have := h j hj; omega
  · omega

theorem Llbc.Val.AllTy.int_nth {es : Val} {t : Ity} {n : Nat} (hty : es.AllTy (.int t))
    (hn : n < es.len) : ∃ b, es.nth n = some (.v_int t b) := by
  induction es generalizing n with
  | v_cons v vs _ ih =>
    simp only [Val.AllTy] at hty
    cases n with
    | zero =>
      obtain ⟨hv, -⟩ := hty
      cases v with
      | v_int t' b => simp only [Val.HasTy] at hv; obtain ⟨rfl, -⟩ := hv; exact ⟨b, rfl⟩
      | _ => simp [Val.HasTy] at hv
    | succ n => exact ih hty.2 (by simp only [Val.len] at hn; omega)
  | _ => simp [Val.len] at hn

/-- The post `∀ j < len, xs[j] ≤ xs[r]` over `i32` elements, as the contract translator writes it. -/
theorem Llbc.Val.isMaxTo_forall_i32 {es : Val} {k m : Nat} {rb : Bits} (h : es.IsMaxTo k m)
    (hk : k = es.len) (hm : m = rb.toNat) (hml : m < es.len) (hty : es.AllTy (.int .i32)) :
    ∀ j : Int, (0 ≤ j ∧ j < 18446744073709551616) → ((!decide (j < (Int.ofNat (Val.len es))) ||
      (match Val.nth es (Int.toNat j) with
       | some (.v_int .i32 e0) => (match Val.nth es (Int.toNat (Int.ofNat (Bits.toNat rb))) with
         | some (.v_int .i32 e1) => decide ((Bits.toInt e0) ≤ (Bits.toInt e1)) | _ => false)
       | _ => false))) = true := by
  simp only [Int.ofNat_eq_natCast]
  rintro j ⟨hj0, -⟩
  by_cases hj : j < (es.len : Int)
  · obtain ⟨x, hx⟩ := hty.int_nth (n := j.toNat) (by omega)
    obtain ⟨y, hy⟩ := hty.int_nth (n := m) hml
    have hle : es.eltI j.toNat ≤ es.eltI m := by unfold Val.IsMaxTo at h; exact h j.toNat (by omega)
    subst hm
    simp only [Val.eltI, hx, hy] at hle
    simp [hx, hy, Int.toNat_natCast, hle]
  · simp only [hj, decide_false, Bool.not_false, Bool.true_or]

/-- The post `xs[0] ≤ xs[r]` over `i32` elements, as the contract translator writes it. -/
theorem Llbc.Val.isMaxTo_zero_i32 {es : Val} {k m : Nat} {rb : Bits} (h : es.IsMaxTo k m)
    (hk : 0 < k) (hm : m = rb.toNat) (hml : m < es.len) (hty : es.AllTy (.int .i32)) :
    (match Val.nth es (Int.toNat (0 : Int)) with
     | some (.v_int .i32 e0) => (match Val.nth es (Int.toNat (Int.ofNat (Bits.toNat rb))) with
       | some (.v_int .i32 e1) => decide ((Bits.toInt e0) ≤ (Bits.toInt e1)) | _ => false)
     | _ => false) = true := by
  obtain ⟨x, hx⟩ := hty.int_nth (n := 0) (by omega)
  obtain ⟨y, hy⟩ := hty.int_nth (n := m) hml
  have hle : es.eltI 0 ≤ es.eltI m := by unfold Val.IsMaxTo at h; exact h 0 hk
  subst hm
  simp only [Val.eltI, hx, hy] at hle
  simp [hx, hy, Int.toNat_natCast, hle]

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
