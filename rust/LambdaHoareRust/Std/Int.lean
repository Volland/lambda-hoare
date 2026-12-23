import LambdaHoareRust.Std.Model

/-!
Assumed contracts of `core`'s integer conversions (R4). Hypotheses of the theorems that use them,
never axioms: each is reviewed (`rust/docs/std.md`), shown satisfiable, and checked against
events recorded from the real `std`.
-/

namespace LambdaHoare.Rust.Std
open LambdaHoare.Rust.Llbc

/-- `<d as From<s>>::from` for unsigned `s` and wider `d`: the result has `d`'s width and the
argument's value. It never panics, and it has no `&mut` argument. -/
def widen (s d : Ity) : Contract where
  pre a := ∃ b, a = vlist [.v_int s b] ∧ b.len = s.width
  post a r o := ∀ b, a = vlist [.v_int s b] →
    ∃ c, r = .r_val (.v_int d c) ∧ c.len = d.width ∧ c.toNat = b.toNat ∧ o = .v_nil

/-- Every admitted call has an allowed outcome, when `d` is at least as wide as `s`. -/
theorem widen_sat {s d : Ity} (hw : s.width ≤ d.width) (a : Val) (h : (widen s d).pre a) :
    ∃ r o, (widen s d).post a r o := by
  obtain ⟨b, rfl, hb⟩ := h
  refine ⟨.r_val (.v_int d (ofNat d.width b.toNat)), .v_nil, fun b' h => ?_⟩
  cases h
  have := Nat.pow_le_pow_right (n := 2) (by omega) hw
  have hlt := b.toNat_lt; rw [hb] at hlt
  exact ⟨_, rfl, ofNat_len _ _, ofNat_toNat _ _ (by omega), rfl⟩

/-- The checker of `widen`. -/
def widen_checked (s d : Ity) : Checked (widen s d) where
  check a r o := match a with
    | .v_cons (.v_int s' b) .v_nil => !(decide (s' = s ∧ b.len = s.width)) || match r with
      | .r_val (.v_int d' c) => decide (d' = d ∧ c.len = d.width ∧ c.toNat = b.toNat ∧ o = .v_nil)
      | _ => false
    | _ => true
  check_iff a r o := by
    constructor
    · rintro h ⟨b, rfl, hb⟩ b' hb'
      cases hb'
      simp only [vlist, hb, and_self, decide_true, Bool.not_true, Bool.false_or] at h
      split at h
      · obtain ⟨rfl, h1, h2, h3⟩ := of_decide_eq_true h; exact ⟨_, rfl, h1, h2, h3⟩
      · cases h
    · intro h
      split
      · rename_i s' b
        by_cases hp : s' = s ∧ b.len = s.width
        · obtain ⟨rfl, hb⟩ := hp
          obtain ⟨c, rfl, h1, h2, h3⟩ := h ⟨b, rfl, hb⟩ b rfl
          simp [hb, h1, h2, h3]
        · simp [hp]
      · rfl

/-- The contract of `<u32 as core::convert::From<u8>>::from` (conformance:
`rust/tests/std-conformance/events/u32_from_u8.json`). -/
def u32_from_u8 : Contract := widen .u8 .u32
theorem u32_from_u8_sat : ∀ a, u32_from_u8.pre a → ∃ r o, u32_from_u8.post a r o :=
  widen_sat (by decide)
def u32_from_u8_checked : Checked u32_from_u8 := widen_checked _ _
/-- The event checker of `u32_from_u8`, and what it decides. -/
def u32_from_u8.check : Val → Ret → Val → Bool := (u32_from_u8_checked).check
theorem u32_from_u8.check_iff (a : Val) (r : Ret) (o : Val) : u32_from_u8.check a r o = true ↔
    (u32_from_u8.pre a → u32_from_u8.post a r o) := (u32_from_u8_checked).check_iff a r o
/-- The contract of `<u32 as core::convert::From<u16>>::from` (conformance:
`rust/tests/std-conformance/events/u32_from_u16.json`). -/
def u32_from_u16 : Contract := widen .u16 .u32
theorem u32_from_u16_sat : ∀ a, u32_from_u16.pre a → ∃ r o, u32_from_u16.post a r o :=
  widen_sat (by decide)
def u32_from_u16_checked : Checked u32_from_u16 := widen_checked _ _
/-- The event checker of `u32_from_u16`, and what it decides. -/
def u32_from_u16.check : Val → Ret → Val → Bool := (u32_from_u16_checked).check
theorem u32_from_u16.check_iff (a : Val) (r : Ret) (o : Val) : u32_from_u16.check a r o = true ↔
    (u32_from_u16.pre a → u32_from_u16.post a r o) := (u32_from_u16_checked).check_iff a r o

/-- A function of two integers of type `t`, by the numbers they stand for. -/
def int2 (t : Ity) (g : Int → Int → Val) : Val → Option (Val × Val)
  | .v_cons (.v_int t1 x) (.v_cons (.v_int t2 y) .v_nil) =>
      if t1 = t ∧ t2 = t ∧ x.len = t.width ∧ y.len = t.width then
        some (g (ival t x) (ival t y), .v_nil) else none
  | _ => none
/-- `Some i` when `t` can hold `i`, else `None`. -/
def fits (t : Ity) (i : Int) : Val := if tmin t ≤ i ∧ i ≤ tmax t then some' (int t i) else none'
/-- `i` moved to the nearest value of `t`. -/
def clamp (t : Ity) (i : Int) : Val := int t (max (tmin t) (min (tmax t) i))

/-- The contract of `core::num::<impl t>::checked_add` (conformance: `events/checked_add.json`):
`Some` of the exact result when `t` can hold it, else `None`. -/
def checked_add (t : Ity) : Contract := computes (int2 t fun x y => fits t (x + y))
theorem checked_add_sat (t : Ity) : ∀ a, (checked_add t).pre a → ∃ r o, (checked_add t).post a r o :=
  computes_sat _
def checked_add_checked (t : Ity) : Checked (checked_add t) := computes_checked _
/-- The event checker of `checked_add`, and what it decides. -/
def checked_add.check (t : Ity) : Val → Ret → Val → Bool := (checked_add_checked t).check
theorem checked_add.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : checked_add.check t a r o = true ↔
    ((checked_add t).pre a → (checked_add t).post a r o) := (checked_add_checked t).check_iff a r o
/-- The contract of `core::num::<impl t>::checked_sub` (conformance: `events/checked_sub.json`):
`Some` of the exact result when `t` can hold it, else `None`. -/
def checked_sub (t : Ity) : Contract := computes (int2 t fun x y => fits t (x - y))
theorem checked_sub_sat (t : Ity) : ∀ a, (checked_sub t).pre a → ∃ r o, (checked_sub t).post a r o :=
  computes_sat _
def checked_sub_checked (t : Ity) : Checked (checked_sub t) := computes_checked _
/-- The event checker of `checked_sub`, and what it decides. -/
def checked_sub.check (t : Ity) : Val → Ret → Val → Bool := (checked_sub_checked t).check
theorem checked_sub.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : checked_sub.check t a r o = true ↔
    ((checked_sub t).pre a → (checked_sub t).post a r o) := (checked_sub_checked t).check_iff a r o
/-- The contract of `core::num::<impl t>::checked_mul` (conformance: `events/checked_mul.json`):
`Some` of the exact result when `t` can hold it, else `None`. -/
def checked_mul (t : Ity) : Contract := computes (int2 t fun x y => fits t (x * y))
theorem checked_mul_sat (t : Ity) : ∀ a, (checked_mul t).pre a → ∃ r o, (checked_mul t).post a r o :=
  computes_sat _
def checked_mul_checked (t : Ity) : Checked (checked_mul t) := computes_checked _
/-- The event checker of `checked_mul`, and what it decides. -/
def checked_mul.check (t : Ity) : Val → Ret → Val → Bool := (checked_mul_checked t).check
theorem checked_mul.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : checked_mul.check t a r o = true ↔
    ((checked_mul t).pre a → (checked_mul t).post a r o) := (checked_mul_checked t).check_iff a r o
/-- The contract of `core::num::<impl t>::saturating_add` (conformance: `events/saturating_add.json`):
the exact result, moved to the nearest value of `t`. -/
def saturating_add (t : Ity) : Contract := computes (int2 t fun x y => clamp t (x + y))
theorem saturating_add_sat (t : Ity) :
    ∀ a, (saturating_add t).pre a → ∃ r o, (saturating_add t).post a r o := computes_sat _
def saturating_add_checked (t : Ity) : Checked (saturating_add t) := computes_checked _
/-- The event checker of `saturating_add`, and what it decides. -/
def saturating_add.check (t : Ity) : Val → Ret → Val → Bool := (saturating_add_checked t).check
theorem saturating_add.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : saturating_add.check t a r o = true ↔
    ((saturating_add t).pre a → (saturating_add t).post a r o) := (saturating_add_checked t).check_iff a r o
/-- The contract of `core::num::<impl t>::saturating_sub` (conformance: `events/saturating_sub.json`):
the exact result, moved to the nearest value of `t`. -/
def saturating_sub (t : Ity) : Contract := computes (int2 t fun x y => clamp t (x - y))
theorem saturating_sub_sat (t : Ity) :
    ∀ a, (saturating_sub t).pre a → ∃ r o, (saturating_sub t).post a r o := computes_sat _
def saturating_sub_checked (t : Ity) : Checked (saturating_sub t) := computes_checked _
/-- The event checker of `saturating_sub`, and what it decides. -/
def saturating_sub.check (t : Ity) : Val → Ret → Val → Bool := (saturating_sub_checked t).check
theorem saturating_sub.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : saturating_sub.check t a r o = true ↔
    ((saturating_sub t).pre a → (saturating_sub t).post a r o) := (saturating_sub_checked t).check_iff a r o
/-- `core::num::<impl t>::abs` for signed `t`; the least value is outside `pre` (it overflows). -/
def absF (t : Ity) : Val → Option (Val × Val)
  | .v_cons (.v_int t1 x) .v_nil =>
      if t1 = t ∧ signed t ∧ x.len = t.width ∧ ival t x ≠ tmin t then
        some (int t (ival t x).natAbs, .v_nil) else none
  | _ => none
/-- The contract of `core::num::<impl t>::abs` (conformance: `events/abs.json`). -/
def abs (t : Ity) : Contract := computes (absF t)
theorem abs_sat (t : Ity) : ∀ a, (abs t).pre a → ∃ r o, (abs t).post a r o := computes_sat _
def abs_checked (t : Ity) : Checked (abs t) := computes_checked _
/-- The event checker of `abs`, and what it decides. -/
def abs.check (t : Ity) : Val → Ret → Val → Bool := (abs_checked t).check
theorem abs.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : abs.check t a r o = true ↔
    ((abs t).pre a → (abs t).post a r o) := (abs_checked t).check_iff a r o

end LambdaHoare.Rust.Std
