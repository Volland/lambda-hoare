import LambdaHoareRust.Total.Arith

/-!
Well-formed values, and totality of the interpreter's scalar operations (R1c): `binv`, `unv` and
the comparison of a switch. A value is well formed when its integers have their type's width, an
array's body is a list and a shared loan's set is not empty. The clauses leave the other values
without a derivation, so totality holds of well-formed inputs only. Untrusted: kernel-checked.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LambdaHoare.Rust.Llbc

/-- The value is a list: `v_nil`, or `v_cons` onto a list. -/
def Val.IsList : Val → Prop
  | .v_nil => True
  | .v_cons _ t => t.IsList
  | _ => False

/-- Well-formed values: integers have their type's width, an array's body is a list, and a shared
loan's set is not empty. -/
def Val.WF : Val → Prop
  | .v_int t b => b.len = t.width
  | .v_adt _ fs => fs.WF
  | .v_cons h t => h.WF ∧ t.WF
  | .v_array es => es.WF ∧ es.IsList
  | .v_box v => v.WF
  | .v_sloan ls v => ls ≠ .ns_nil ∧ v.WF
  | .v_mborrow _ v => v.WF
  | _ => True

theorem decEq_false {α : Type} {i : DecidableEq α} {a b : α} (h : a ≠ b) :
    i a b = .isFalse h := by
  cases e : i a b with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl
theorem decEq_true {α : Type} {i : DecidableEq α} {a : α} : i a a = .isTrue rfl := by
  cases e : i a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem Num.size (n : Num) : sizeOf n = n.toNat + 1 := by
  induction n <;> simp [Num.toNat] at *; omega
theorem Bits.size (b : Bits) : sizeOf b = 2 * b.len + 1 := by
  induction b with
  | bnil => rfl
  | bc x b ih => cases x <;> simp [Bits.len, ih] <;> omega
theorem Ity.size (t : Ity) : sizeOf t = 1 := by cases t <;> rfl
theorem Bit.size (t : Bit) : sizeOf t = 1 := by cases t <;> rfl
theorem Ity.width_le (t : Ity) : 8 ≤ t.width ∧ t.width ≤ 128 := by cases t <;> decide

/-- A scalar result: well formed and small. -/
def Bres.WF : Bres → Prop
  | .br_ok v => v.WF ∧ sizeOf v ≤ 300
  | .br_flt _ => True

theorem intOk {t : Ity} {b : Bits} (h : b.len = t.width) : Bres.WF (.br_ok (.v_int t b)) := by
  have := t.width_le; have := b.size; have := t.size
  simp [Bres.WF, Val.WF, h]; omega
theorem boolOk (b : Bit) : Bres.WF (.br_ok (.v_bool b)) := by
  have := b.size; simp [Bres.WF, Val.WF]; omega

theorem Ovm?_sat {n} (h : 1 ≤ n) (m : Om) (a : Ares) (t : Ity) (ha : a.bits.len = t.width) :
    Sat (Ovm? n m a t) fun r => r.1.WF := by
  fuel n
  cases m <;> cases a <;> simp [Ovm?] <;> first | exact intOk ha | trivial
theorem Zdiv?_sat {n} (h : 1 ≤ n) (m : Om) (k : FaultKind) : Sat (Zdiv? n m k) fun r => r.1.WF := by
  fuel n; cases m <;> exact ⟨_, rfl, trivial⟩

/-- The arithmetic operators. -/
def Binop.IsArith : Binop → Prop
  | .bo_add _ | .bo_sub _ | .bo_mul _ | .bo_div _ | .bo_rem _ => True
  | _ => False
/-- The shifts. -/
def Binop.IsShift : Binop → Prop
  | .bo_shl _ | .bo_shr _ => True
  | _ => False
/-- The bitwise operators. -/
def Binop.IsBit : Binop → Prop
  | .bo_xor | .bo_and | .bo_or => True
  | _ => False

theorem Arith?_sat {n} (o : Binop) (ho : o.IsArith) (t : Ity) (x y : Bits)
    (hx : x.len = t.width) (hy : y.len = t.width) (h : 300 ≤ n) :
    Sat (Arith? n o t x y) fun r => r.1.WF := by
  have hw := t.width_le
  fuel n
  obtain ⟨⟨s, _⟩, es, -⟩ := Ity_sg?_sat (n := n) (by omega) t
  cases o <;> simp only [Binop.IsArith] at ho
  case bo_add m =>
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Iadd?_sat (n := n) s x y (by omega) (by omega) (by omega)
    simp at l1
    obtain ⟨⟨r, _⟩, e2, l2⟩ := Ovm?_sat (n := n) (by omega) m a t (by omega)
    simp [Arith?, es, e1, e2]; exact l2
  case bo_sub m =>
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Isub?_sat (n := n) s x y (by omega) (by omega) (by omega)
    simp at l1
    obtain ⟨⟨r, _⟩, e2, l2⟩ := Ovm?_sat (n := n) (by omega) m a t (by omega)
    simp [Arith?, es, e1, e2]; exact l2
  case bo_mul m =>
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Imul?_sat (n := n) s x y (by omega) (by omega) (by omega)
    simp at l1
    obtain ⟨⟨r, _⟩, e2, l2⟩ := Ovm?_sat (n := n) (by omega) m a t (by omega)
    simp [Arith?, es, e1, e2]; exact l2
  case bo_div m =>
    obtain ⟨⟨z, _⟩, e0, l0⟩ := Zdiv?_sat (n := n) (by omega) m .fk_div_zero
    obtain ⟨⟨q, r, f, _⟩, e1, l1, l1'⟩ := Idiv?_sat (n := n) s x y (by omega) (by omega) (by omega)
    simp at l1 l1'
    obtain ⟨⟨a, _⟩, e3, l3⟩ := Mkres?_len (n := n) (by omega) f q
    simp at l3
    obtain ⟨⟨v, _⟩, e2, l2⟩ := Ovm?_sat (n := n) (by omega) m a t (by omega)
    cases ez : Iszero? n y with
    | some r => cases r; simp [Arith?, ez, e0]; exact l0
    | none =>
      rcases Iszero?_or (n := n) y (by omega) with ⟨r, e, -⟩ | ⟨⟨r⟩, e, -⟩
      · simp [ez] at e
      · simp [Arith?, ez, e, es, e1, e3, e2]; exact l2
  case bo_rem m =>
    obtain ⟨⟨z, _⟩, e0, l0⟩ := Zdiv?_sat (n := n) (by omega) m .fk_rem_zero
    obtain ⟨⟨q, r, f, _⟩, e1, l1, l1'⟩ := Idiv?_sat (n := n) s x y (by omega) (by omega) (by omega)
    simp at l1 l1'
    obtain ⟨⟨a, _⟩, e3, l3⟩ := Mkres?_len (n := n) (by omega) f r
    simp at l3
    obtain ⟨⟨v, _⟩, e2, l2⟩ := Ovm?_sat (n := n) (by omega) m a t (by omega)
    cases ez : Iszero? n y with
    | some r => cases r; simp [Arith?, ez, e0]; exact l0
    | none =>
      rcases Iszero?_or (n := n) y (by omega) with ⟨r, e, -⟩ | ⟨⟨r⟩, e, -⟩
      · simp [ez] at e
      · simp [Arith?, ez, e, es, e1, e3, e2]; exact l2

theorem Shdo?_sat {n} (o : Binop) (ho : o.IsShift) (t : Ity) (x : Bits) (k : Num)
    (hx : x.len = t.width) (hk : k.toNat < 128) (h : 300 ≤ n) :
    Sat (Shdo? n o t x k) fun r => r.1.WF := by
  have hw := t.width_le
  fuel n
  obtain ⟨⟨s, _⟩, es, -⟩ := Ity_sg?_sat (n := n) (by omega) t
  obtain ⟨⟨f, _⟩, ef, -⟩ := Fill?_sat (n := n) s x (by omega) (by omega)
  obtain ⟨⟨r, _⟩, e1, l1⟩ := Shln?_sat (n := n) k x (by omega) (by omega)
  obtain ⟨⟨r', _⟩, e2, l2⟩ := Shrn?_sat (n := n) f k x (by omega) (by omega)
  simp at l1 l2
  cases o <;> simp only [Binop.IsShift] at ho
  · simp [Shdo?, e1]; exact intOk (by omega)
  · simp [Shdo?, es, ef, e2]; exact intOk (by omega)
theorem Shok?_sat {n} (y : Bits) (w : Num) (hy : y.len ≤ 128) (hw : w.toNat ≤ 128) (h : 300 ≤ n) :
    Sat (Shok? n y w) fun r => ∀ k, r.1 = .sh_in k → k.toNat < 128 := by
  fuel n
  rcases Bval?_or (n := n) y .z (by omega) with ⟨⟨v, p⟩, e1, l1⟩ | ⟨⟨p⟩, e1, -⟩
  · simp [Num.toNat] at l1
    by_cases hv : v.toNat < w.toNat
    · obtain ⟨⟨q⟩, e2, -⟩ := Nlt?_sat (n := n) v w hv (by omega)
      simp [Shok?, e1, e2]; omega
    · obtain ⟨⟨q⟩, e2, -⟩ := Nge?_sat (n := n) v w (by omega) (by omega)
      cases e3 : Nlt? n v w with
      | some r => obtain ⟨r⟩ := r; exact absurd r.lt hv
      | none => simp [Shok?, e1, e2, e3]
  · cases e2 : Bval? n y .z with
    | none => simp [Shok?, e1, e2]
    | some r =>
      obtain ⟨v, q⟩ := r
      cases e3 : Nlt? n v w with
      | some r => obtain ⟨r⟩ := r; have := r.lt; simp [Shok?, e2, e3]; omega
      | none =>
        obtain ⟨⟨q⟩, e4, -⟩ := Nge?_sat (n := n) v w (by
          by_cases hv : v.toNat < w.toNat
          · obtain ⟨r, e, -⟩ := Nlt?_sat (n := n) v w hv (by omega); simp [e3] at e
          · omega) (by omega)
        simp [Shok?, e2, e3, e4]
theorem Shift?_sat {n} (o : Binop) (ho : o.IsShift) (t u : Ity) (x y : Bits)
    (hx : x.len = t.width) (hy : y.len = u.width) (h : 310 ≤ n) :
    Sat (Shift? n o t x y) fun r => r.1.WF := by
  have hw := t.width_le; have hu := u.width_le
  fuel n
  obtain ⟨⟨w, _⟩, e1, l1⟩ := Ity_w?_sat (n := n) (by omega) t
  simp at l1
  obtain ⟨⟨v, _⟩, e2, l2⟩ := Shok?_sat (n := n) y w (by omega) (by omega) (by omega)
  have key : Sat (Shk2? n o t x y v) fun r => r.1.WF := by
    fuel n
    cases v with
    | sh_in k =>
      obtain ⟨⟨r, _⟩, e3, l3⟩ := Shdo?_sat (n := n) o ho t x k hx (l2 k rfl) (by omega)
      simp [Shk2?, e3]; exact l3
    | sh_out =>
      obtain ⟨⟨k, _⟩, e3, l3⟩ := Ity_lg?_sat (n := n) (by omega) t
      simp at l3
      obtain ⟨⟨y2, _⟩, e4, l4⟩ := Lowk?_sat (n := n) k y (by omega) (by omega)
      simp at l4
      rcases Bval?_or (n := n) y2 .z (by omega) with ⟨⟨a, _⟩, e5, l5⟩ | ⟨⟨b⟩, -, -⟩
      · obtain ⟨⟨r, _⟩, e6, l6⟩ := Shdo?_sat (n := n) o ho t x a hx (by simpa [Num.toNat] using l5) (by omega)
        have em : ∃ m p, Shmode? n o = some ⟨m, p⟩ := by
          fuel n; cases o <;> simp only [Binop.IsShift] at ho <;> exact ⟨_, _, rfl⟩
        obtain ⟨m, p, em⟩ := em
        cases m <;> simp [Shk2?, em, e3, e4, e5, e6] <;> first | exact l6 | trivial
      · have := b.big; simp [Num.toNat] at this; omega
  obtain ⟨⟨r, _⟩, e3, l3⟩ := key
  simp [Shift?, e1, e2, e3]; exact l3

theorem Bitw?_sat {n} (o : Binop) (ho : o.IsBit) (x y : Bits) (e : x.len = y.len)
    (h : x.len + 3 ≤ n) : Sat (Bitw? n o x y) fun r => r.1.len = x.len := by
  fuel n
  obtain ⟨⟨a, _⟩, e1, l1⟩ := Xorb?_sat (n := n) x y e (by omega)
  obtain ⟨⟨b, _⟩, e2, l2⟩ := Andb?_sat (n := n) x y e (by omega)
  obtain ⟨⟨c, _⟩, e3, l3⟩ := Orb?_sat (n := n) x y e (by omega)
  cases o <;> simp only [Binop.IsBit] at ho <;> simp [Bitw?, e1, e2, e3] <;> assumption
theorem Bitb?_sat {n} (o : Binop) (ho : o.IsBit) (x y : Bit) (h : 2 ≤ n) :
    Sat (Bitb? n o x y) fun _ => True := by
  fuel n
  obtain ⟨⟨a, _⟩, e1, l1⟩ := Bxor?_sat (n := n) (by omega) x y
  obtain ⟨⟨b, _⟩, e2, l2⟩ := Band?_sat (n := n) (by omega) x y
  obtain ⟨⟨c, _⟩, e3, l3⟩ := Bor?_sat (n := n) (by omega) x y
  cases o <;> simp only [Binop.IsBit] at ho <;> simp [Bitb?, e1, e2, e3]
theorem Cmpres?_sat {n} (o : Binop) (h1 : ¬o.IsArith) (h2 : ¬o.IsShift) (h3 : ¬o.IsBit) (c : Cmp3)
    (h : 1 ≤ n) : Sat (Cmpres? n o c) fun _ => True := by
  fuel n
  cases o <;> simp only [Binop.IsArith, Binop.IsShift, Binop.IsBit, not_true] at h1 h2 h3 <;>
    cases c <;> exact ⟨_, rfl, trivial⟩

/-- The class of an operator. -/
def Binop.cls : Binop → Bcl
  | .bo_add _ | .bo_sub _ | .bo_mul _ | .bo_div _ | .bo_rem _ => .cl_arith
  | .bo_shl _ | .bo_shr _ => .cl_shift
  | .bo_xor | .bo_and | .bo_or => .cl_bit
  | _ => .cl_cmp
theorem Bclass?_eq {n} (o : Binop) (h : 1 ≤ n) : ∃ p, Bclass? n o = some ⟨o.cls, p⟩ := by
  fuel n; cases o <;> exact ⟨_, rfl⟩

/-- Well-formed scalar views. -/
def Scv.WF : Scv → Prop
  | .sc_int t b => b.len = t.width
  | _ => True

theorem Bin2?_sat {n} (o : Binop) (a b : Scv) (ha : a.WF) (hb : b.WF) (h : 320 ≤ n) :
    Sat (Bin2? n o a b) fun r => r.1.WF := by
  fuel n
  obtain ⟨p, ec⟩ := Bclass?_eq (n := n) o (by omega)
  have hsc : o.cls = .cl_shift → o.IsShift := by cases o <;> simp [Binop.cls, Binop.IsShift]
  have hac : o.cls = .cl_arith → o.IsArith := by cases o <;> simp [Binop.cls, Binop.IsArith]
  have hbc : o.cls = .cl_bit → o.IsBit := by cases o <;> simp [Binop.cls, Binop.IsBit]
  have hcc : o.cls = .cl_cmp → ¬o.IsArith ∧ ¬o.IsShift ∧ ¬o.IsBit := by
    cases o <;> simp [Binop.cls, Binop.IsArith, Binop.IsShift, Binop.IsBit]
  have ns : ∀ c, c ≠ .cl_shift → ∃ p, Notshift? n c = some ⟨p⟩ := by
    intro c hc; fuel n; cases c <;> first | exact absurd rfl hc | exact ⟨_, rfl⟩
  have bb : ∀ c, c = .cl_arith ∨ c = .cl_shift → ∃ p, Boolbad? n c = some ⟨p⟩ := by
    intro c hc; fuel n; rcases hc with rfl | rfl <;> exact ⟨_, rfl⟩
  generalize o.cls = c at *
  cases a with
  | sc_other => simp [Bin2?, Bres.WF]
  | sc_int t x =>
    have hw := t.width_le
    simp only [Scv.WF] at ha
    cases b with
    | sc_other => simp [Bin2?, Bres.WF]
    | sc_bool y => simp [Bin2?, Bres.WF]
    | sc_int u y =>
      simp only [Scv.WF] at hb
      by_cases htu : t = u
      · subst htu
        have hd : decEq t t = .isTrue rfl := by cases t <;> rfl
        cases c with
        | cl_arith =>
          obtain ⟨⟨r, _⟩, e1, l1⟩ := Arith?_sat (n := n) o (hac rfl) t x y ha hb (by omega)
          simp [Bin2?, ec, hd, e1]; exact l1
        | cl_shift =>
          obtain ⟨⟨r, _⟩, e1, l1⟩ := Shift?_sat (n := n) o (hsc rfl) t t x y ha hb (by omega)
          simp [Bin2?, ec, hd, e1]; exact l1
        | cl_bit =>
          obtain ⟨⟨r, _⟩, e1, l1⟩ := Bitw?_sat (n := n) o (hbc rfl) x y (by omega) (by omega)
          simp [Bin2?, ec, hd, e1]; exact intOk (l1.trans ha)
        | cl_cmp =>
          obtain ⟨n1, n2, n3⟩ := hcc rfl
          obtain ⟨⟨s, _⟩, es, -⟩ := Ity_sg?_sat (n := n) (by omega) t
          obtain ⟨⟨q, _⟩, e1, -⟩ := Cmpi?_sat (n := n) s x y (by omega) (by omega) (by omega)
          obtain ⟨⟨r, _⟩, e2, -⟩ := Cmpres?_sat (n := n) o n1 n2 n3 q (by omega)
          simp [Bin2?, ec, hd, es, e1, e2]; exact boolOk r
      · have hd : decEq t u = .isFalse htu := decEq_false htu
        obtain ⟨⟨q⟩, e0, -⟩ := Ityne?_sat (n := n) (by omega) t u htu
        by_cases hs : c = .cl_shift
        · subst hs
          obtain ⟨⟨r, _⟩, e1, l1⟩ := Shift?_sat (n := n) o (hsc rfl) t u x y ha hb (by omega)
          simp [Bin2?, ec, hd, e1]; exact l1
        · obtain ⟨q', e1⟩ := ns c hs
          cases c <;> simp at hs <;> simp [Bin2?, ec, hd, e0, e1, Bres.WF]
  | sc_bool x =>
    cases b with
    | sc_other => simp [Bin2?, Bres.WF]
    | sc_int u y => simp [Bin2?, Bres.WF]
    | sc_bool y =>
      cases c with
      | cl_arith => obtain ⟨q, e⟩ := bb _ (.inl rfl); simp [Bin2?, ec, e, Bres.WF]
      | cl_shift => obtain ⟨q, e⟩ := bb _ (.inr rfl); simp [Bin2?, ec, e, Bres.WF]
      | cl_bit =>
        obtain ⟨⟨r, _⟩, e1, -⟩ := Bitb?_sat (n := n) o (hbc rfl) x y (by omega)
        simp [Bin2?, ec, e1]; exact boolOk r
      | cl_cmp =>
        obtain ⟨n1, n2, n3⟩ := hcc rfl
        obtain ⟨⟨q, _⟩, e1, -⟩ := Cmpu?_sat (n := n) (.bc x .bnil) (.bc y .bnil) rfl (by simp [Bits.len]; omega)
        obtain ⟨⟨r, _⟩, e2, -⟩ := Cmpres?_sat (n := n) o n1 n2 n3 q (by omega)
        simp [Bin2?, ec, e1, e2]; exact boolOk r

theorem Kdn?_eq {n} (k : Kd) (h : 1 ≤ n) : ∃ m p, Kdn? n k = some ⟨m, p⟩ ∧ m.toNat = k.ctorIdx := by
  fuel n; cases k <;> exact ⟨_, _, rfl, rfl⟩
theorem Kne?_sat {n} (a b : Kd) (hab : a ≠ b) (h : 14 ≤ n) : Sat (Kne? n a b) fun _ => True := by
  fuel n
  obtain ⟨k, p, e1, l1⟩ := Kdn?_eq (n := n) a (by omega)
  obtain ⟨j, q, e2, l2⟩ := Kdn?_eq (n := n) b (by omega)
  have hb : a.ctorIdx ≤ 11 := by cases a <;> decide
  have hne : k ≠ j := by
    intro h; subst h; rw [l1] at l2
    cases a <;> cases b <;> first | exact hab rfl | exact absurd l2 (by decide)
  obtain ⟨⟨r⟩, e3, -⟩ := Nne?_sat (n := n) k j hne (by omega)
  simp [Kne?, e1, e2, e3]
theorem Kout2?_sat {n} (k a b : Kd) (h1 : k ≠ a) (h2 : k ≠ b) (h : 15 ≤ n) :
    Sat (Kout2? n k a b) fun _ => True := by
  fuel n
  obtain ⟨⟨p⟩, e1, -⟩ := Kne?_sat (n := n) k a h1 (by omega)
  obtain ⟨⟨q⟩, e2, -⟩ := Kne?_sat (n := n) k b h2 (by omega)
  simp [Kout2?, e1, e2]
theorem Kout3?_sat {n} (k a b c : Kd) (h1 : k ≠ a) (h2 : k ≠ b) (h3 : k ≠ c) (h : 15 ≤ n) :
    Sat (Kout3? n k a b c) fun _ => True := by
  fuel n
  obtain ⟨⟨p⟩, e1, -⟩ := Kne?_sat (n := n) k a h1 (by omega)
  obtain ⟨⟨q⟩, e2, -⟩ := Kne?_sat (n := n) k b h2 (by omega)
  obtain ⟨⟨r⟩, e3, -⟩ := Kne?_sat (n := n) k c h3 (by omega)
  simp [Kout3?, e1, e2, e3]
theorem Kout4?_sat {n} (k a b c d : Kd) (h1 : k ≠ a) (h2 : k ≠ b) (h3 : k ≠ c) (h4 : k ≠ d)
    (h : 15 ≤ n) : Sat (Kout4? n k a b c d) fun _ => True := by
  fuel n
  obtain ⟨⟨p⟩, e1, -⟩ := Kne?_sat (n := n) k a h1 (by omega)
  obtain ⟨⟨q⟩, e2, -⟩ := Kne?_sat (n := n) k b h2 (by omega)
  obtain ⟨⟨r⟩, e3, -⟩ := Kne?_sat (n := n) k c h3 (by omega)
  obtain ⟨⟨s⟩, e4, -⟩ := Kne?_sat (n := n) k d h4 (by omega)
  simp [Kout4?, e1, e2, e3, e4]

/-- A value's kind. -/
def Val.kd : Val → Kd
  | .v_bot => .kd_bot | .v_bool _ => .kd_bool | .v_int _ _ => .kd_int | .v_adt _ _ => .kd_adt
  | .v_nil => .kd_nil | .v_cons _ _ => .kd_cons | .v_array _ => .kd_array | .v_box _ => .kd_box
  | .v_mloan _ => .kd_mloan | .v_sloan _ _ => .kd_sloan | .v_mborrow _ _ => .kd_mborrow
  | .v_sborrow _ _ => .kd_sborrow
theorem Kind?_eq {n} (v : Val) (h : 1 ≤ n) : ∃ p, Kind? n v = some ⟨v.kd, p⟩ := by
  fuel n; cases v <;> exact ⟨_, rfl⟩

theorem Scal?_sat {n} (v : Val) (hv : v.WF) (h : 20 ≤ n) : Sat (Scal? n v) fun r => r.1.WF := by
  fuel n
  obtain ⟨p, e1⟩ := Kind?_eq (n := n) v (by omega)
  by_cases h1 : v.kd = .kd_int
  · cases v <;> simp [Val.kd] at h1; simp [Scal?]; exact hv
  by_cases h2 : v.kd = .kd_bool
  · cases v <;> simp [Val.kd] at h2; simp [Scal?, Scv.WF]
  obtain ⟨⟨q⟩, e2, -⟩ := Kout2?_sat (n := n) v.kd .kd_int .kd_bool h1 h2 (by omega)
  cases v <;> simp [Val.kd] at h1 h2 e2 <;> simp [Scal?, e1, Val.kd, e2, Scv.WF]
theorem Binv?_sat {n} (o : Binop) (v w : Val) (hv : v.WF) (hw : w.WF) (h : 330 ≤ n) :
    Sat (Binv? n o v w) fun r => r.1.WF := by
  fuel n
  obtain ⟨⟨a, _⟩, e1, l1⟩ := Scal?_sat (n := n) v hv (by omega)
  obtain ⟨⟨b, _⟩, e2, l2⟩ := Scal?_sat (n := n) w hw (by omega)
  obtain ⟨⟨r, _⟩, e3, l3⟩ := Bin2?_sat (n := n) o a b l1 l2 (by omega)
  simp [Binv?, e1, e2, e3]; exact l3

theorem Unv?_sat {n} (o : Unop) (v : Val) (hv : v.WF) (h : 330 ≤ n) :
    Sat (Unv? n o v) fun r => r.1.WF := by
  fuel n
  obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
  by_cases h1 : v.kd = .kd_int
  · cases v <;> simp [Val.kd] at h1
    rename_i t b
    have hw := t.width_le
    simp only [Val.WF] at hv
    cases o with
    | uo_not =>
      obtain ⟨⟨r, _⟩, e1, l1⟩ := Notb?_sat (n := n) b (by omega)
      simp [Unv?, e1]; exact intOk (l1.trans hv)
    | uo_neg m =>
      obtain ⟨⟨s, _⟩, es, -⟩ := Ity_sg?_sat (n := n) (by omega) t
      cases s with
      | sg_u => simp [Unv?, es, Bres.WF]
      | sg_s =>
        obtain ⟨⟨r, _⟩, e1, l1⟩ := Neg2?_sat (n := n) b (by omega)
        obtain ⟨⟨f, _⟩, e2, -⟩ := Minq?_sat (n := n) b (by omega) (by omega)
        obtain ⟨⟨a, _⟩, e3, l3⟩ := Mkres?_len (n := n) (by omega) f r
        simp at l1 l3
        obtain ⟨⟨z, _⟩, e4, l4⟩ := Ovm?_sat (n := n) (by omega) m a t (by omega)
        simp [Unv?, es, e1, e2, e3, e4]; exact l4
    | uo_cast u =>
      obtain ⟨⟨s, _⟩, es, -⟩ := Ity_sg?_sat (n := n) (by omega) t
      obtain ⟨⟨f, _⟩, e1, -⟩ := Fill?_sat (n := n) s b (by omega) (by omega)
      obtain ⟨⟨w, _⟩, e2, l2⟩ := Ity_w?_sat (n := n) (by omega) u
      have hu := u.width_le
      simp at l2
      obtain ⟨⟨r, _⟩, e3, l3⟩ := Resize?_sat (n := n) f b w (by omega)
      simp [Unv?, es, e1, e2, e3]; exact intOk (l3.trans l2)
  obtain ⟨⟨q1⟩, e1, -⟩ := Kne?_sat (n := n) v.kd .kd_int h1 (by omega)
  by_cases h2 : v.kd = .kd_bool
  · cases v <;> simp [Val.kd] at h2
    rename_i b
    cases o with
    | uo_not =>
      obtain ⟨⟨c, _⟩, e, -⟩ := Bnot?_sat (n := n) (by omega) b
      simp [Unv?, e]; exact boolOk c
    | uo_neg m => simp only [Val.kd] at e1 ek; simp [Unv?, ek, e1, Bres.WF]
    | uo_cast u =>
      obtain ⟨⟨w, _⟩, e2, l2⟩ := Ity_w?_sat (n := n) (by omega) u
      have hu := u.width_le
      simp at l2
      obtain ⟨⟨r, _⟩, e3, l3⟩ := Resize?_sat (n := n) .k0 (.bc b .bnil) w (by omega)
      simp [Unv?, e2, e3]; exact intOk (l3.trans l2)
  obtain ⟨⟨q⟩, e2, -⟩ := Kout2?_sat (n := n) v.kd .kd_int .kd_bool h1 h2 (by omega)
  obtain ⟨⟨q'⟩, e3, -⟩ := Kout2?_sat (n := n) v.kd .kd_bool .kd_int h2 h1 (by omega)
  cases v <;> simp only [Val.kd, not_true, reduceCtorEq] at h1 h2 e1 e2 e3 ek <;>
    cases o <;> simp [Unv?, ek, e1, e2, e3, Bres.WF]

theorem Veqs?_sat {n} (v w : Val) (hv : v.WF) (hw : w.WF) (h : 330 ≤ n) :
    Sat (Veqs? n v w) fun _ => True := by
  fuel n
  obtain ⟨⟨a, _⟩, e1, l1⟩ := Scal?_sat (n := n) v hv (by omega)
  obtain ⟨⟨b, _⟩, e2, l2⟩ := Scal?_sat (n := n) w hw (by omega)
  have eq : ∀ {n} c, 1 ≤ n → Sat (Eqo? n c) fun _ => True := by
    intro n c h; fuel n; cases c <;> exact ⟨_, rfl, trivial⟩
  have key : Sat (Veq2? n a b) fun _ => True := by
    fuel n
    cases a with
    | sc_other => simp [Veq2?]
    | sc_bool x =>
      cases b with
      | sc_other => simp [Veq2?]
      | sc_int u y => simp [Veq2?]
      | sc_bool y =>
        obtain ⟨⟨q, _⟩, e3, -⟩ := Cmpu?_sat (n := n) (.bc x .bnil) (.bc y .bnil) rfl (by simp [Bits.len]; omega)
        obtain ⟨⟨r, _⟩, e4, -⟩ := eq (n := n) q (by omega)
        simp [Veq2?, e3, e4]
    | sc_int t x =>
      cases b with
      | sc_other => simp [Veq2?]
      | sc_bool y => simp [Veq2?]
      | sc_int u y =>
        have hw := t.width_le
        simp only [Scv.WF] at l1 l2
        by_cases htu : t = u
        · subst htu
          have hd : decEq t t = .isTrue rfl := by cases t <;> rfl
          obtain ⟨⟨q, _⟩, e3, -⟩ := Cmpu?_sat (n := n) x y (by omega) (by omega)
          obtain ⟨⟨r, _⟩, e4, -⟩ := eq (n := n) q (by omega)
          simp [Veq2?, hd, e3, e4]
        · have hd : decEq t u = .isFalse htu := decEq_false htu
          obtain ⟨⟨q⟩, e0, -⟩ := Ityne?_sat (n := n) (by omega) t u htu
          simp [Veq2?, hd, e0]
  obtain ⟨⟨r, _⟩, e3, -⟩ := key
  simp [Veqs?, e1, e2, e3]

end LambdaHoare.Rust.Llbc
