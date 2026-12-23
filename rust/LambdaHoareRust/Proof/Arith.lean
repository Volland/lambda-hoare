import LambdaHoareRust.Statement
import LambdaHoareRust.Std.Computes
import Lean

/-!
What the signature's bit arithmetic computes, in terms of `Bits.toNat` (`Statement.lean`):
the facts a proof over symbolic integers uses instead of inverting the adder bit by bit.
Untrusted, proved over the export.
-/

namespace LambdaHoare.Rust.Llbc

/-- A bit as a number. -/
def Bit.val : Bit → Nat
  | .k0 => 0
  | .k1 => 1

@[simp] theorem Bit.val_k0 : Bit.val .k0 = 0 := rfl
@[simp] theorem Bit.val_k1 : Bit.val .k1 = 1 := rfl
@[simp] theorem Bits.len_bnil : Bits.len .bnil = 0 := rfl
@[simp] theorem Bits.len_bc (x : Bit) (bs : Bits) : Bits.len (.bc x bs) = bs.len + 1 := rfl
@[simp] theorem Bits.toNat_bnil : Bits.toNat .bnil = 0 := rfl
@[simp] theorem Bits.toNat_bc (x : Bit) (bs : Bits) : Bits.toNat (.bc x bs) = 2 * bs.toNat + x.val := by
  cases x <;> rfl

theorem Bit.val_le (x : Bit) : x.val ≤ 1 := by cases x <;> decide

theorem Bits.toNat_lt (bs : Bits) : bs.toNat < 2 ^ bs.len := by
  induction bs with
  | bnil => decide
  | bc x bs ih => simp only [toNat_bc, len_bc, Nat.pow_succ]; have := x.val_le; omega

/-- A full adder adds. -/
theorem Fa.spec {c x y s co : Bit} (h : Fa c x y s co) : s.val + 2 * co.val = c.val + x.val + y.val := by
  cases h <;> rfl

/-- The ripple-carry adder adds, carry included, on strings of one width. -/
theorem Addc.spec {c : Bit} {a b r : Bits} {co : Bit} (h : Addc c a b r co) :
    b.len = a.len ∧ r.len = a.len ∧ r.toNat + 2 ^ a.len * co.val = a.toNat + b.toNat + c.val := by
  induction h with
  | addc_nil => simp
  | @addc_cons c x a y b s r co c1 _ hf ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := hf.spec
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    simp only [Bits.toNat_bc, Bits.len_bc, Nat.pow_succ]
    generalize 2 ^ a.len = P at h3 ⊢
    cases co <;> simp at h3 ⊢ <;> omega

/-- Unsigned addition and its overflow flag: `z` is the sum modulo `2 ^ w`, `f` says whether it
wrapped. -/
theorem iadd_u {X Y Z : Bits} {A : Ares} {F : Bit} (hi : Iadd .sg_u X Y A) (ha : Aflag A Z F) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat + 2 ^ Y.len * F.val = X.toNat + Y.toNat := by
  cases hi with
  | binop_add_unsigned hc =>
    cases ha; obtain ⟨h1, h2, h3⟩ := hc.spec; refine ⟨h1.symm, h2.trans h1.symm, ?_⟩; rw [h1]; simpa using h3
  | binop_add_unsigned_overflow hc =>
    cases ha; obtain ⟨h1, h2, h3⟩ := hc.spec; refine ⟨h1.symm, h2.trans h1.symm, ?_⟩; rw [h1]; simpa using h3

/-- Unsigned addition that did not wrap: the exact sum. -/
theorem iadd_u_ok {X Y Z : Bits} (hi : Iadd .sg_u X Y (.ar_ok Z)) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat = X.toNat + Y.toNat := by
  simpa using iadd_u hi .aflag_ok

/-- Unsigned addition that wrapped: the sum reached `2 ^ w`. -/
theorem iadd_u_ovf {X Y Z : Bits} (hi : Iadd .sg_u X Y (.ar_ovf Z)) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat + 2 ^ Y.len = X.toNat + Y.toNat := by
  simpa using iadd_u hi .aflag_ovf

/-- Unsigned addition with overflow flag (`bi_addo` on an unsigned type): `z` is the sum modulo
`2 ^ w` and `f` says whether it wrapped. -/
theorem addo_u {X Y Z : Bits} {A : Ares} {F : Bit} (ho : Oflag .bi_addo .sg_u X Y A)
    (ha : Aflag A Z F) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat + 2 ^ Y.len * F.val = X.toNat + Y.toNat := by
  cases ho with
  | oflag_add hi => exact iadd_u hi ha

theorem two_mul_lt {a b x y : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (h : a < b) : 2 * a + x < 2 * b + y := by
  omega

/-- Unsigned comparison (most significant bit last in the string, compared first): on strings of
one width, the outcome orders the numbers. -/
theorem Cmpu.spec {a b : Bits} {o : Cmp3} (h : Cmpu a b o) :
    a.len = b.len ∧ (o = .c3_lt → a.toNat < b.toNat) ∧ (o = .c3_eq → a.toNat = b.toNat) ∧
      (o = .c3_gt → b.toNat < a.toNat) := by
  induction h with
  | cmpu_nil => simp
  | cmpu_cons hb _ ih =>
    obtain ⟨hl, h1, h2, h3⟩ := ih
    refine ⟨by simp [hl], ?_⟩
    simp only [Bits.toNat_bc]
    cases hb with
    | cmpb_lt => exact ⟨fun _ => two_mul_lt (Bit.val_le _) (Bit.val_le _) (h1 rfl), (fun e => nomatch e),
        (fun e => nomatch e)⟩
    | cmpb_gt => exact ⟨(fun e => nomatch e), (fun e => nomatch e),
        fun _ => two_mul_lt (Bit.val_le _) (Bit.val_le _) (h3 rfl)⟩
    | cmpb_00 => exact ⟨(fun e => nomatch e), fun _ => by have := h2 rfl; simp only [Bit.val_k0]; omega,
        (fun e => nomatch e)⟩
    | cmpb_01 => exact ⟨fun _ => by have := h2 rfl; simp only [Bit.val_k0, Bit.val_k1]; omega,
        (fun e => nomatch e), (fun e => nomatch e)⟩
    | cmpb_10 => exact ⟨(fun e => nomatch e), (fun e => nomatch e),
        fun _ => by have := h2 rfl; simp only [Bit.val_k0, Bit.val_k1]; omega⟩
    | cmpb_11 => exact ⟨(fun e => nomatch e), fun _ => by have := h2 rfl; simp only [Bit.val_k1]; omega,
        (fun e => nomatch e)⟩

theorem Zeros.spec {w : Num} {b : Bits} (h : Zeros w b) : b.len = w.toNat ∧ b.toNat = 0 := by
  induction h with
  | zeros_z => simp [Num.toNat]
  | zeros_s _ ih => simp [Num.toNat, ih.1, ih.2]

theorem Zlike.spec {a z : Bits} (h : Zlike a z) : z.len = a.len ∧ z.toNat = 0 := by
  induction h with
  | zlike_nil => simp
  | zlike_cons _ ih => simp [ih.1, ih.2]

/-- A discriminant's bits (`n2b`): the variant number, when it fits the width. -/
theorem N2b.spec {w n : Num} {b : Bits} (h : N2b w n b) :
    b.len = w.toNat ∧ (n.toNat < 2 ^ w.toNat → b.toNat = n.toNat) := by
  induction h with
  | n2b_z hz => obtain ⟨h1, h2⟩ := hz.spec; exact ⟨h1, fun _ => by simp [h2, Num.toNat]⟩
  | @n2b_s N R B Z C ha hz _ ih =>
    obtain ⟨hl, hv⟩ := ih
    obtain ⟨hzl, hz0⟩ := hz.spec
    obtain ⟨_, hrl, hs⟩ := ha.spec
    refine ⟨by omega, fun hn => ?_⟩
    simp only [Num.toNat] at hn ⊢
    have hb := hv (by omega)
    have hr := R.toNat_lt
    rw [hrl, hl] at hr
    rw [hl] at hs
    cases C <;> simp at hs <;> omega

theorem Nplus.spec {a b c : Num} (h : Nplus a b c) : c.toNat = a.toNat + b.toNat := by
  induction h with
  | nplus_z => simp [Num.toNat]
  | nplus_s _ ih => simp only [Num.toNat, ih]; omega

theorem W8.spec {w : Num} (h : W8 w) : w.toNat = 8 := by cases h; rfl
theorem W16.spec {w : Num} (h : W16 w) : w.toNat = 16 := by
  cases h with | w16_def hp h8 => rw [hp.spec, h8.spec]
theorem W32.spec {w : Num} (h : W32 w) : w.toNat = 32 := by
  cases h with | w32_def hp h16 => rw [hp.spec, h16.spec]
theorem W64.spec {w : Num} (h : W64 w) : w.toNat = 64 := by
  cases h with | w64_def hp h32 => rw [hp.spec, h32.spec]
theorem W128.spec {w : Num} (h : W128 w) : w.toNat = 128 := by
  cases h with | w128_def hp h64 => rw [hp.spec, h64.spec]

/-- An integer type's width judgment: the width of `Ity.width`. -/
theorem Ity_w.spec {t : Ity} {w : Num} (h : Ity_w t w) : w.toNat = t.width := by
  cases h <;> rename_i hw <;> simp only [hw.spec, Ity.width]

/-- `Strip` only removes shared loans, and an integer, or a list of integers, has none. -/
theorem Strip.plain {v w : Val} {t : Ity} (hty : v.AllTy (.int t) ∨ v.HasTy (.int t))
    (h : Strip v w) : w = v := by
  induction h with
  | strip_cons _ _ iht ihh =>
    rcases hty with hty | hty
    · simp only [Val.AllTy] at hty
      rw [iht (Or.inl hty.2), ihh (Or.inr hty.1)]
    · simp [Val.HasTy] at hty
  | strip_sloan => rcases hty with hty | hty <;> simp [Val.AllTy, Val.HasTy] at hty
  | strip_adt => rcases hty with hty | hty <;> simp [Val.AllTy, Val.HasTy] at hty
  | strip_array => rcases hty with hty | hty <;> simp [Val.AllTy, Val.HasTy] at hty
  | strip_box => rcases hty with hty | hty <;> simp [Val.AllTy, Val.HasTy] at hty
  | strip_mborrow => rcases hty with hty | hty <;> simp [Val.AllTy, Val.HasTy] at hty
  | _ => rfl

/-- An integer has no borrow, so a walk that ends or resolves one leaves it alone. -/
theorem Tv.plainInt {op : Top} {v w : Val} {o : Tout} {t : Ity} (hty : v.HasTy (.int t))
    (h : Tv op v w o) : w = v ∧ o = .ot_none := by
  cases v <;> simp [Val.HasTy] at hty
  cases h; exact ⟨rfl, rfl⟩

/-- The same for a list of integers, whatever its length. -/
theorem Tv.plain {op : Top} {t : Ity} : ∀ {v w : Val} {o : Tout}, v.AllTy (.int t) → Tv op v w o →
    w = v ∧ o = .ot_none
  | .v_nil, _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .v_cons _ _, _, _, hty, h => by
    simp only [Val.AllTy] at hty
    cases h with | tv_cons hk hh =>
    obtain ⟨rfl, rfl⟩ := Tv.plainInt hty.1 hh
    cases hk with | tvk_none hk =>
    obtain ⟨rfl, rfl⟩ := Tv.plain hty.2 hk
    exact ⟨rfl, rfl⟩
  | .v_bot, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_bool _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_int _ _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_adt _ _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_array _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_box _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_mborrow _ _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_mloan _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_sborrow _ _, _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_sloan _ _, _, _, hty, _ => by simp [Val.AllTy] at hty

/-- No loan is outstanding in a list of integers. -/
theorem Dob.plain {m : Mode} {t : Ity} : ∀ {v : Val} {o : Obs}, v.AllTy (.int t) → Dob m v o →
    o = .ob_none
  | .v_nil, _, _, h => by cases h; rfl
  | .v_cons x _, _, hty, h => by
    simp only [Val.AllTy] at hty
    cases h with | dob_cons hk hh =>
    cases x <;> simp [Val.HasTy] at hty
    cases hh
    cases hk with | dobk_none hk => exact Dob.plain hty.2 hk
  | .v_bot, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_bool _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_int _ _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_adt _ _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_array _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_box _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_mborrow _ _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_mloan _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_sborrow _ _, _, hty, _ => by simp [Val.AllTy] at hty
  | .v_sloan _ _, _, hty, _ => by simp [Val.AllTy] at hty

/-- A list of integers with one more integer at the end. -/
theorem Val.AllTy.push {t : Ity} {x : Bits} (hx : x.len = t.width) :
    ∀ {es : Val}, es.AllTy (.int t) → (vlist (Std.toList es ++ [.v_int t x])).AllTy (.int t)
  | .v_nil, _ => by simp [Std.toList, vlist, Val.AllTy, Val.HasTy, hx]
  | .v_cons _ _, h => by
    simp only [Val.AllTy] at h
    simp only [Std.toList, List.cons_append, vlist, Val.AllTy]
    exact ⟨h.1, Val.AllTy.push hx h.2⟩
  | .v_bot, h => by simp [Val.AllTy] at h
  | .v_bool _, h => by simp [Val.AllTy] at h
  | .v_int _ _, h => by simp [Val.AllTy] at h
  | .v_adt _ _, h => by simp [Val.AllTy] at h
  | .v_array _, h => by simp [Val.AllTy] at h
  | .v_box _, h => by simp [Val.AllTy] at h
  | .v_mborrow _ _, h => by simp [Val.AllTy] at h
  | .v_mloan _, h => by simp [Val.AllTy] at h
  | .v_sborrow _ _, h => by simp [Val.AllTy] at h
  | .v_sloan _ _, h => by simp [Val.AllTy] at h

/-- The length judgment: `Val.len`. -/
theorem Vlen.spec {v : Val} {n : Num} (h : Vlen v n) : n.toNat = v.len := by
  induction h with
  | vlen_nil => rfl
  | vlen_cons _ ih => simp [Num.toNat, Val.len, ih]

theorem Cmpi.u {a b : Bits} {o : Cmp3} (h : Cmpi .sg_u a b o) : Cmpu a b o := by
  cases h; assumption

/-- `Cmpu.spec` for a known outcome: the fact `omega` uses. -/
theorem Cmpu.lt {a b : Bits} (h : Cmpu a b .c3_lt) : a.toNat < b.toNat := h.spec.2.1 rfl
theorem Cmpu.eq' {a b : Bits} (h : Cmpu a b .c3_eq) : a.toNat = b.toNat := h.spec.2.2.1 rfl
theorem Cmpu.gt {a b : Bits} (h : Cmpu a b .c3_gt) : b.toNat < a.toNat := h.spec.2.2.2 rfl

end LambdaHoare.Rust.Llbc
