import LambdaHoareRust.ExecFn
import LambdaHoareRust.Statement

/-!
Totality of the generated interpreter's arithmetic (R1c). For each judgment `J` over bit strings,
`J?_sat` says that `J?` returns a result on every well-formed input, for every fuel above a bound
linear in the inputs' lengths, and gives the lengths of what it returns. Untrusted: kernel-checked.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LambdaHoare.Rust.Llbc

/-- The option holds a result with property `Q`. -/
def Sat {α : Sort _} (o : Option α) (Q : α → Prop) : Prop := ∃ r, o = some r ∧ Q r

@[simp] theorem sat_some {α : Sort _} {a : α} {Q : α → Prop} : Sat (some a) Q ↔ Q a :=
  ⟨fun ⟨_, h, q⟩ => by cases h; exact q, fun h => ⟨a, rfl, h⟩⟩

theorem Sat.imp {α : Sort _} {o : Option α} {P Q : α → Prop} (h : Sat o P) (f : ∀ r, P r → Q r) :
    Sat o Q := h.elim fun r hr => ⟨r, hr.1, f r hr.2⟩

/-- Take one unit of fuel. -/
macro "fuel" n:ident : tactic =>
  `(tactic| (cases $n:ident; (exfalso; omega); rename_i $n:ident))

theorem Fa?_sat {n} (h : 1 ≤ n) (a b c) : Sat (Fa? n a b c) fun _ => True := by
  fuel n; cases a <;> cases b <;> cases c <;> exact ⟨_, rfl, trivial⟩
theorem Bnot?_sat {n} (h : 1 ≤ n) (a) : Sat (Bnot? n a) fun _ => True := by
  fuel n; cases a <;> exact ⟨_, rfl, trivial⟩
theorem Band?_sat {n} (h : 1 ≤ n) (a b) : Sat (Band? n a b) fun _ => True := by
  fuel n; cases a <;> cases b <;> exact ⟨_, rfl, trivial⟩
theorem Bor?_sat {n} (h : 1 ≤ n) (a b) : Sat (Bor? n a b) fun _ => True := by
  fuel n; cases a <;> cases b <;> exact ⟨_, rfl, trivial⟩
theorem Bxor?_sat {n} (h : 1 ≤ n) (a b) : Sat (Bxor? n a b) fun r => r.1 = .k0 ↔ a = b := by
  fuel n; cases a <;> cases b <;> exact ⟨_, rfl, by simp⟩
theorem Ity_sg?_sat {n} (h : 1 ≤ n) (t) : Sat (Ity_sg? n t) fun _ => True := by
  fuel n; cases t <;> exact ⟨_, rfl, trivial⟩
theorem Bitn?_sat {n} (h : 1 ≤ n) (b) : Sat (Bitn? n b) fun r => r.1.toNat ≤ 1 := by
  fuel n; cases b <;> exact ⟨_, rfl, by simp [Num.toNat]⟩
theorem Cmpb?_sat {n} (h : 1 ≤ n) (o a b) : Sat (Cmpb? n o a b) fun _ => True := by
  fuel n; cases o <;> cases a <;> cases b <;> exact ⟨_, rfl, trivial⟩
theorem Mkres?_sat {n} (h : 1 ≤ n) (f : Bit) (b : Bits) :
    Sat (Mkres? n f b) fun r => r.1 = .ar_ok b ∨ r.1 = .ar_ovf b := by
  fuel n; cases f <;> exact ⟨_, rfl, by simp⟩
theorem Sovf_add?_sat {n} (h : 1 ≤ n) (a b c) : Sat (Sovf_add? n a b c) fun _ => True := by
  fuel n; cases a <;> cases b <;> cases c <;> exact ⟨_, rfl, trivial⟩
theorem Sovf_sub?_sat {n} (h : 1 ≤ n) (a b c) : Sat (Sovf_sub? n a b c) fun _ => True := by
  fuel n; cases a <;> cases b <;> cases c <;> exact ⟨_, rfl, trivial⟩

theorem Nplus?_sat : ∀ {n} (a b : Num), a.toNat + 1 ≤ n →
    Sat (Nplus? n a b) fun r => r.1.toNat = a.toNat + b.toNat
  | 0, _, _, h => absurd h (by omega)
  | n + 1, .z, b, _ => by simp [Nplus?, Num.toNat]
  | n + 1, .s a, b, h => by
    obtain ⟨⟨r, p⟩, e, l⟩ := Nplus?_sat (n := n) a b (by simp [Num.toNat] at h; omega)
    simp [Nplus?, e, Num.toNat] at l ⊢; omega

theorem W8?_sat {n} (h : 1 ≤ n) : Sat (W8? n) fun r => r.1.toNat = 8 := by
  fuel n; exact ⟨_, rfl, rfl⟩
theorem W16?_sat {n} (h : 10 ≤ n) : Sat (W16? n) fun r => r.1.toNat = 16 := by
  fuel n
  obtain ⟨⟨r, p⟩, e, l⟩ := W8?_sat (n := n) (by omega)
  obtain ⟨⟨q, p'⟩, e', l'⟩ := Nplus?_sat (n := n) r r (by simp at l; omega)
  simp [W16?, e, e'] at l l' ⊢; omega
theorem W32?_sat {n} (h : 18 ≤ n) : Sat (W32? n) fun r => r.1.toNat = 32 := by
  fuel n
  obtain ⟨⟨r, p⟩, e, l⟩ := W16?_sat (n := n) (by omega)
  obtain ⟨⟨q, p'⟩, e', l'⟩ := Nplus?_sat (n := n) r r (by simp at l; omega)
  simp [W32?, e, e'] at l l' ⊢; omega
theorem W64?_sat {n} (h : 34 ≤ n) : Sat (W64? n) fun r => r.1.toNat = 64 := by
  fuel n
  obtain ⟨⟨r, p⟩, e, l⟩ := W32?_sat (n := n) (by omega)
  obtain ⟨⟨q, p'⟩, e', l'⟩ := Nplus?_sat (n := n) r r (by simp at l; omega)
  simp [W64?, e, e'] at l l' ⊢; omega
theorem W128?_sat {n} (h : 66 ≤ n) : Sat (W128? n) fun r => r.1.toNat = 128 := by
  fuel n
  obtain ⟨⟨r, p⟩, e, l⟩ := W64?_sat (n := n) (by omega)
  obtain ⟨⟨q, p'⟩, e', l'⟩ := Nplus?_sat (n := n) r r (by simp at l; omega)
  simp [W128?, e, e'] at l l' ⊢; omega
theorem Ity_w?_sat {n} (h : 67 ≤ n) (t) : Sat (Ity_w? n t) fun r => r.1.toNat = t.width := by
  fuel n
  obtain ⟨⟨_, _⟩, e1, l1⟩ := W8?_sat (n := n) (by omega)
  obtain ⟨⟨_, _⟩, e2, l2⟩ := W16?_sat (n := n) (by omega)
  obtain ⟨⟨_, _⟩, e3, l3⟩ := W32?_sat (n := n) (by omega)
  obtain ⟨⟨_, _⟩, e4, l4⟩ := W64?_sat (n := n) (by omega)
  obtain ⟨⟨_, _⟩, e5, l5⟩ := W128?_sat (n := n) (by omega)
  cases t <;> simp [Ity_w?, Ity.width, e1, e2, e3, e4, e5] at * <;> assumption

theorem Zeros?_sat : ∀ {n} (w : Num), w.toNat + 1 ≤ n →
    Sat (Zeros? n w) fun r => r.1.len = w.toNat
  | 0, _, h => absurd h (by omega)
  | n + 1, .z, _ => by simp [Zeros?, Num.toNat, Bits.len]
  | n + 1, .s w, h => by
    obtain ⟨⟨r, p⟩, e, l⟩ := Zeros?_sat (n := n) w (by simp [Num.toNat] at h; omega)
    simp [Zeros?, e, Num.toNat, Bits.len] at l ⊢; omega
theorem Zlike?_sat : ∀ {n} (a : Bits), a.len + 1 ≤ n → Sat (Zlike? n a) fun r => r.1.len = a.len
  | 0, _, h => absurd h (by omega)
  | n + 1, .bnil, _ => by simp [Zlike?, Bits.len]
  | n + 1, .bc x a, h => by
    obtain ⟨⟨r, p⟩, e, l⟩ := Zlike?_sat (n := n) a (by simp [Bits.len] at h; omega)
    simp [Zlike?, e, Bits.len] at l ⊢; omega
theorem Olike?_sat : ∀ {n} (a : Bits), a.len + 1 ≤ n → Sat (Olike? n a) fun r => r.1.len = a.len
  | 0, _, h => absurd h (by omega)
  | n + 1, .bnil, _ => by simp [Olike?, Bits.len]
  | n + 1, .bc x a, h => by
    obtain ⟨⟨r, p⟩, e, l⟩ := Olike?_sat (n := n) a (by simp [Bits.len] at h; omega)
    simp [Olike?, e, Bits.len] at l ⊢; omega
theorem Notb?_sat : ∀ {n} (a : Bits), a.len + 1 ≤ n → Sat (Notb? n a) fun r => r.1.len = a.len
  | 0, _, h => absurd h (by omega)
  | n + 1, .bnil, _ => by simp [Notb?, Bits.len]
  | n + 1, .bc x a, h => by
    simp only [Bits.len] at h
    obtain ⟨⟨r, p⟩, e, l⟩ := Notb?_sat (n := n) a (by omega)
    obtain ⟨⟨s, q⟩, e', -⟩ := Bnot?_sat (n := n) (by omega) x
    simp [Notb?, e, e', Bits.len] at l ⊢; omega
theorem Iszero?_or : ∀ {n} (a : Bits), a.len + 1 ≤ n →
    Sat (Iszero? n a) (fun _ => True) ∨ Sat (Nonzero? n a) fun _ => True
  | 0, _, h => absurd h (by omega)
  | n + 1, .bnil, _ => by simp [Iszero?]
  | n + 1, .bc .k1 a, _ => by simp [Nonzero?]
  | n + 1, .bc .k0 a, h => by
    rcases Iszero?_or (n := n) a (by simp [Bits.len] at h; omega) with ⟨⟨r⟩, e, -⟩ | ⟨⟨r⟩, e, -⟩
    · simp [Iszero?, e]
    · right; simp [Nonzero?, e]
theorem Addc?_sat : ∀ {n} (c : Bit) (a b : Bits), a.len = b.len → a.len + 2 ≤ n →
    Sat (Addc? n c a b) fun r => r.1.len = a.len
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, c, .bnil, .bnil, _, _ => by simp [Addc?]
  | n + 1, c, .bnil, .bc _ _, e, _ => by simp [Bits.len] at e
  | n + 1, c, .bc _ _, .bnil, e, _ => by simp [Bits.len] at e
  | n + 1, c, .bc x a, .bc y b, e, h => by
    simp only [Bits.len] at e h
    obtain ⟨⟨s, c1, p⟩, e1, -⟩ := Fa?_sat (n := n) (by omega) c x y
    obtain ⟨⟨r, o, q⟩, e2, l⟩ := Addc?_sat (n := n) c1 a b (by omega) (by omega)
    simp [Addc?, e1, e2, Bits.len] at l ⊢; omega
theorem Andb?_sat : ∀ {n} (a b : Bits), a.len = b.len → a.len + 2 ≤ n →
    Sat (Andb? n a b) fun r => r.1.len = a.len
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .bnil, .bnil, _, _ => by simp [Andb?]
  | n + 1, .bnil, .bc _ _, e, _ => by simp [Bits.len] at e
  | n + 1, .bc _ _, .bnil, e, _ => by simp [Bits.len] at e
  | n + 1, .bc x a, .bc y b, e, h => by
    simp only [Bits.len] at e h
    obtain ⟨⟨s, p⟩, e1, -⟩ := Band?_sat (n := n) (by omega) x y
    obtain ⟨⟨r, q⟩, e2, l⟩ := Andb?_sat (n := n) a b (by omega) (by omega)
    simp [Andb?, e1, e2, Bits.len] at l ⊢; omega
theorem Orb?_sat : ∀ {n} (a b : Bits), a.len = b.len → a.len + 2 ≤ n →
    Sat (Orb? n a b) fun r => r.1.len = a.len
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .bnil, .bnil, _, _ => by simp [Orb?]
  | n + 1, .bnil, .bc _ _, e, _ => by simp [Bits.len] at e
  | n + 1, .bc _ _, .bnil, e, _ => by simp [Bits.len] at e
  | n + 1, .bc x a, .bc y b, e, h => by
    simp only [Bits.len] at e h
    obtain ⟨⟨s, p⟩, e1, -⟩ := Bor?_sat (n := n) (by omega) x y
    obtain ⟨⟨r, q⟩, e2, l⟩ := Orb?_sat (n := n) a b (by omega) (by omega)
    simp [Orb?, e1, e2, Bits.len] at l ⊢; omega
theorem Xorb?_sat : ∀ {n} (a b : Bits), a.len = b.len → a.len + 2 ≤ n →
    Sat (Xorb? n a b) fun r => r.1.len = a.len
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .bnil, .bnil, _, _ => by simp [Xorb?]
  | n + 1, .bnil, .bc _ _, e, _ => by simp [Bits.len] at e
  | n + 1, .bc _ _, .bnil, e, _ => by simp [Bits.len] at e
  | n + 1, .bc x a, .bc y b, e, h => by
    simp only [Bits.len] at e h
    obtain ⟨⟨s, p⟩, e1, -⟩ := Bxor?_sat (n := n) (by omega) x y
    obtain ⟨⟨r, q⟩, e2, l⟩ := Xorb?_sat (n := n) a b (by omega) (by omega)
    simp [Xorb?, e1, e2, Bits.len] at l ⊢; omega
theorem Msb?_sat : ∀ {n} (a : Bits), 1 ≤ a.len → a.len + 1 ≤ n → Sat (Msb? n a) fun _ => True
  | 0, _, _, h => absurd h (by omega)
  | n + 1, .bnil, h, _ => by simp [Bits.len] at h
  | n + 1, .bc x .bnil, _, _ => by simp [Msb?]
  | n + 1, .bc x (.bc y a), _, h => by
    obtain ⟨⟨r, p⟩, e, -⟩ := Msb?_sat (n := n) (.bc y a) (by simp [Bits.len]) (by simp [Bits.len] at h ⊢; omega)
    simp [Msb?, e]
/-- `unsnoc` splits off the top bit, which `msb` also finds. -/
theorem Unsnoc?_sat : ∀ {n} (a : Bits), 1 ≤ a.len → a.len + 1 ≤ n →
    Sat (Unsnoc? n a) fun r => r.1.len + 1 = a.len ∧ Sat (Msb? n a) fun m => m.1 = r.2.1
  | 0, _, _, h => absurd h (by omega)
  | n + 1, .bnil, h, _ => by simp [Bits.len] at h
  | n + 1, .bc x .bnil, _, _ => by simp [Unsnoc?, Msb?, Bits.len]
  | n + 1, .bc x (.bc y a), _, h => by
    obtain ⟨⟨r, b, p⟩, e, l, ⟨m, q⟩, e', l'⟩ :=
      Unsnoc?_sat (n := n) (.bc y a) (by simp [Bits.len]) (by simp [Bits.len] at h ⊢; omega)
    simp [Unsnoc?, Msb?, e, e', Bits.len] at l l' ⊢; exact ⟨l, l'⟩
theorem Snoc?_sat : ∀ {n} (a : Bits) (b : Bit), a.len + 1 ≤ n →
    Sat (Snoc? n a b) fun r => r.1.len = a.len + 1
  | 0, _, _, h => absurd h (by omega)
  | n + 1, .bnil, _, _ => by simp [Snoc?, Bits.len]
  | n + 1, .bc x a, b, h => by
    obtain ⟨⟨r, p⟩, e, l⟩ := Snoc?_sat (n := n) a b (by simp [Bits.len] at h; omega)
    simp [Snoc?, e, Bits.len] at l ⊢; omega
theorem Shl1?_sat {n} (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 2 ≤ n) :
    Sat (Shl1? n a) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨r, b, p⟩, e, l, -⟩ := Unsnoc?_sat (n := n) a h1 (by omega)
  simp [Shl1?, e, Bits.len] at l ⊢; omega
theorem Shr1?_sat {n} (b : Bit) (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 1 ≤ n) :
    Sat (Shr1? n b a) fun r => r.1.len = a.len := by
  fuel n
  cases a with
  | bnil => simp [Bits.len] at h1
  | bc x a =>
    obtain ⟨⟨r, p⟩, e, l⟩ := Snoc?_sat (n := n) a b (by simp [Bits.len] at h; omega)
    simp [Shr1?, e, Bits.len] at l ⊢; omega
theorem Neg2?_sat {n} (a : Bits) (h : a.len + 3 ≤ n) :
    Sat (Neg2? n a) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨r, p⟩, e, l⟩ := Notb?_sat (n := n) a (by omega)
  obtain ⟨⟨z, q⟩, e2, l2⟩ := Zlike?_sat (n := n) a (by omega)
  simp at l l2
  obtain ⟨⟨s, c, t⟩, e3, l3⟩ := Addc?_sat (n := n) .k1 r z (by omega) (by omega)
  simp [Neg2?, e, e2, e3] at l3 ⊢; omega
theorem Bdec?_sat {n} (a : Bits) (h : a.len + 3 ≤ n) :
    Sat (Bdec? n a) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨z, q⟩, e2, l2⟩ := Olike?_sat (n := n) a (by omega)
  simp at l2
  obtain ⟨⟨s, c, t⟩, e3, l3⟩ := Addc?_sat (n := n) .k0 a z (by omega) (by omega)
  simp [Bdec?, e2, e3] at l3 ⊢; omega
theorem Cmpu?_sat : ∀ {n} (a b : Bits), a.len = b.len → a.len + 2 ≤ n →
    Sat (Cmpu? n a b) fun _ => True
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .bnil, .bnil, _, _ => by simp [Cmpu?]
  | n + 1, .bnil, .bc _ _, e, _ => by simp [Bits.len] at e
  | n + 1, .bc _ _, .bnil, e, _ => by simp [Bits.len] at e
  | n + 1, .bc x a, .bc y b, e, h => by
    simp only [Bits.len] at e h
    obtain ⟨⟨r, q⟩, e2, -⟩ := Cmpu?_sat (n := n) a b (by omega) (by omega)
    obtain ⟨⟨s, p⟩, e1, -⟩ := Cmpb?_sat (n := n) (by omega) r x y
    simp [Cmpu?, e1, e2]
theorem Flipmsb?_sat {n} (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 2 ≤ n) :
    Sat (Flipmsb? n a) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨r, b, p⟩, e, l, -⟩ := Unsnoc?_sat (n := n) a h1 (by omega)
  obtain ⟨⟨c, q⟩, e2, -⟩ := Bnot?_sat (n := n) (by omega) b
  simp at l
  obtain ⟨⟨s, t⟩, e3, l3⟩ := Snoc?_sat (n := n) r c (by omega)
  simp [Flipmsb?, e, e2, e3] at l3 ⊢; omega
theorem Cmpi?_sat {n} (s : Sgn) (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len)
    (h : a.len + 3 ≤ n) : Sat (Cmpi? n s a b) fun _ => True := by
  fuel n
  cases s with
  | sg_u =>
    obtain ⟨⟨r, q⟩, e2, -⟩ := Cmpu?_sat (n := n) a b e (by omega)
    simp [Cmpi?, e2]
  | sg_s =>
    obtain ⟨⟨r, q⟩, e2, l2⟩ := Flipmsb?_sat (n := n) a h1 (by omega)
    obtain ⟨⟨s, p⟩, e3, l3⟩ := Flipmsb?_sat (n := n) b (by omega) (by omega)
    simp at l2 l3
    obtain ⟨⟨t, u⟩, e4, -⟩ := Cmpu?_sat (n := n) r s (by omega) (by omega)
    simp [Cmpi?, e2, e3, e4]

/-- The bits of an arithmetic result. -/
def Ares.bits : Ares → Bits
  | .ar_ok b | .ar_ovf b => b

theorem Mkres?_len {n} (h : 1 ≤ n) (f : Bit) (b : Bits) :
    Sat (Mkres? n f b) fun r => r.1.bits.len = b.len :=
  (Mkres?_sat h f b).imp fun r hr => by rcases hr with hr | hr <;> simp [hr, Ares.bits]

theorem Iadd?_sat {n} (s : Sgn) (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len)
    (h : a.len + 3 ≤ n) : Sat (Iadd? n s a b) fun r => r.1.bits.len = a.len := by
  fuel n
  obtain ⟨⟨r, c, p⟩, e1, l1⟩ := Addc?_sat (n := n) .k0 a b e (by omega)
  simp at l1
  cases s with
  | sg_u => cases c <;> simp [Iadd?, e1, Ares.bits, l1]
  | sg_s =>
    obtain ⟨⟨x, _⟩, e2, -⟩ := Msb?_sat (n := n) a h1 (by omega)
    obtain ⟨⟨y, _⟩, e3, -⟩ := Msb?_sat (n := n) b (by omega) (by omega)
    obtain ⟨⟨z, _⟩, e4, -⟩ := Msb?_sat (n := n) r (by omega) (by omega)
    obtain ⟨⟨f, _⟩, e5, -⟩ := Sovf_add?_sat (n := n) (by omega) x y z
    obtain ⟨⟨o, _⟩, e6, l6⟩ := Mkres?_len (n := n) (by omega) f r
    simp [Iadd?, e1, e2, e3, e4, e5, e6] at l6 ⊢; omega
theorem Isub?_sat {n} (s : Sgn) (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len)
    (h : a.len + 3 ≤ n) : Sat (Isub? n s a b) fun r => r.1.bits.len = a.len := by
  fuel n
  obtain ⟨⟨nb, _⟩, e0, l0⟩ := Notb?_sat (n := n) b (by omega)
  simp at l0
  obtain ⟨⟨r, c, p⟩, e1, l1⟩ := Addc?_sat (n := n) .k1 a nb (by omega) (by omega)
  simp at l1
  cases s with
  | sg_u =>
    obtain ⟨⟨f, _⟩, e5, -⟩ := Bnot?_sat (n := n) (by omega) c
    obtain ⟨⟨o, _⟩, e6, l6⟩ := Mkres?_len (n := n) (by omega) f r
    simp [Isub?, e0, e1, e5, e6] at l6 ⊢; omega
  | sg_s =>
    obtain ⟨⟨x, _⟩, e2, -⟩ := Msb?_sat (n := n) a h1 (by omega)
    obtain ⟨⟨y, _⟩, e3, -⟩ := Msb?_sat (n := n) b (by omega) (by omega)
    obtain ⟨⟨z, _⟩, e4, -⟩ := Msb?_sat (n := n) r (by omega) (by omega)
    obtain ⟨⟨f, _⟩, e5, -⟩ := Sovf_sub?_sat (n := n) (by omega) x y z
    obtain ⟨⟨o, _⟩, e6, l6⟩ := Mkres?_len (n := n) (by omega) f r
    simp [Isub?, e0, e1, e2, e3, e4, e5, e6] at l6 ⊢; omega

theorem Umul_acc?_sat : ∀ {n} (acc x : Bits) (ox : Bit) (b : Bits), 1 ≤ acc.len →
    acc.len = x.len → b.len + acc.len + 3 ≤ n →
    Sat (Umul_acc? n acc x ox b) fun r => r.1.len = acc.len
  | 0, _, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, acc, x, ox, .bnil, _, _, _ => by simp [Umul_acc?]
  | n + 1, acc, x, ox, .bc k b, h1, e, h => by
    simp only [Bits.len] at h
    obtain ⟨⟨x1, o, _⟩, e1, l1⟩ := Shl1?_sat (n := n) x (by omega) (by omega)
    obtain ⟨⟨ox1, _⟩, e2, -⟩ := Bor?_sat (n := n) (by omega) ox o
    simp at l1
    cases k with
    | k0 =>
      obtain ⟨⟨r, f, _⟩, e3, l3⟩ := Umul_acc?_sat (n := n) acc x1 ox1 b h1 (by omega) (by omega)
      simp [Umul_acc?, e1, e2, e3] at l3 ⊢; omega
    | k1 =>
      obtain ⟨⟨a1, c, _⟩, e4, l4⟩ := Addc?_sat (n := n) .k0 acc x e (by omega)
      obtain ⟨⟨f1, _⟩, e5, -⟩ := Bor?_sat (n := n) (by omega) c ox
      simp at l4
      obtain ⟨⟨r, f, _⟩, e3, l3⟩ := Umul_acc?_sat (n := n) a1 x1 ox1 b (by omega) (by omega) (by omega)
      obtain ⟨⟨f2, _⟩, e6, -⟩ := Bor?_sat (n := n) (by omega) f1 f
      simp [Umul_acc?, e1, e2, e3, e4, e5, e6] at l3 ⊢; omega
theorem Umul?_sat {n} (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len)
    (h : 2 * a.len + 4 ≤ n) : Sat (Umul? n a b) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨z, _⟩, e1, l1⟩ := Zlike?_sat (n := n) a (by omega)
  simp at l1
  obtain ⟨⟨r, f, _⟩, e2, l2⟩ := Umul_acc?_sat (n := n) z a .k0 b (by omega) (by omega) (by omega)
  simp [Umul?, e1, e2] at l2 ⊢; omega
theorem Absb?_sat {n} (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 4 ≤ n) :
    Sat (Absb? n a) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨x, _⟩, e1, -⟩ := Msb?_sat (n := n) a h1 (by omega)
  obtain ⟨⟨r, _⟩, e2, l2⟩ := Neg2?_sat (n := n) a (by omega)
  cases x <;> simp [Absb?, e1, e2] at l2 ⊢; omega
/-- A string with top bit 1 is the signed minimum or not it. -/
theorem Ismin?_or {n} (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 2 ≤ n) :
    Sat (Msb? n a) (fun r => r.1 = .k0) ∨ (Sat (Msb? n a) (fun r => r.1 = .k1) ∧
      (Sat (Ismin? n a) (fun _ => True) ∨ Sat (Nonmin? n a) fun _ => True)) := by
  fuel n
  obtain ⟨⟨r, b, p⟩, e, l, -⟩ := Unsnoc?_sat (n := n) a h1 (by omega)
  obtain ⟨⟨r', b', p'⟩, e', l', ⟨m, q⟩, e2, l2⟩ := Unsnoc?_sat (n := n + 1) a h1 (by omega)
  obtain rfl : b' = b := by
    clear l l' l2 e e' e2
    have : ∀ {a i j x y}, Unsnoc a i x → Unsnoc a j y → x = y := by
      intro a i j x y h; induction h generalizing j y with
      | unsnoc_one => intro h; cases h; rfl
      | unsnoc_more _ ih => intro h; cases h with | unsnoc_more h => exact ih h
    exact this p' p
  simp at l l2
  cases m with
  | k0 => simp [e2]
  | k1 =>
    subst l2
    rcases Iszero?_or (n := n) r (by omega) with ⟨⟨z⟩, e3, -⟩ | ⟨⟨z⟩, e3, -⟩
    · simp [e2, Ismin?, e, e3]
    · simp [e2, Nonmin?, e, e3]
theorem Smag?_sat {n} (f x y : Bit) (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 4 ≤ n) :
    Sat (Smag? n f x y a) fun r => r.1.bits.len = a.len := by
  fuel n
  obtain ⟨⟨m, _⟩, e1, -⟩ := Msb?_sat (n := n) a h1 (by omega)
  obtain ⟨⟨g, _⟩, e2, -⟩ := Bor?_sat (n := n) (by omega) f m
  obtain ⟨⟨o, _⟩, e3, l3⟩ := Mkres?_len (n := n) (by omega) g a
  obtain ⟨⟨r, _⟩, e4, l4⟩ := Neg2?_sat (n := n) a (by omega)
  obtain ⟨⟨o2, _⟩, e5, l5⟩ := Mkres?_len (n := n) (by omega) f r
  obtain ⟨⟨o3, _⟩, e6, l6⟩ := Mkres?_len (n := n) (by omega) f a
  obtain ⟨⟨d, _⟩, e7, l7⟩ := Bxor?_sat (n := n) (by omega) x y
  simp at l3 l4 l5 l6 l7
  by_cases hxy : x = y
  · subst hxy
    have hself : decEq x x = .isTrue rfl := by cases x <;> rfl
    simp [Smag?, hself, e1, e2, e3, l3]
  · have hd : d = .k1 := by cases d <;> simp_all
    subst hd
    have hdec : decEq x y = .isFalse hxy := by cases x <;> cases y <;> first | rfl | exact absurd rfl hxy
    rcases Ismin?_or (n := n) a h1 (by omega) with ⟨⟨u, _⟩, e8, l8⟩ | ⟨⟨⟨u, _⟩, e8, l8⟩, ⟨⟨q⟩, e9, -⟩ | ⟨⟨q⟩, e9, -⟩⟩
    · simp at l8; subst l8
      simp [Smag?, hdec, e4, e5, e7, e8, l4, l5]
    · simp at l8; subst l8
      simp [Smag?, hdec, e4, e6, e7, e8, e9, l6]
    · simp at l8; subst l8
      cases e10 : Ismin? n a with
      | none => simp [Smag?, hdec, e4, e6, e7, e8, e9, e10, l6, l4, Ares.bits]
      | some q' => cases q'; simp [Smag?, hdec, e4, e6, e7, e8, e9, e10, l6, l4]
theorem Imul?_sat {n} (s : Sgn) (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len)
    (h : 2 * a.len + 6 ≤ n) : Sat (Imul? n s a b) fun r => r.1.bits.len = a.len := by
  fuel n
  cases s with
  | sg_u =>
    obtain ⟨⟨r, f, _⟩, e1, l1⟩ := Umul?_sat (n := n) a b h1 e (by omega)
    obtain ⟨⟨o, _⟩, e2, l2⟩ := Mkres?_len (n := n) (by omega) f r
    simp [Imul?, e1, e2] at l1 l2 ⊢; omega
  | sg_s =>
    obtain ⟨⟨ma, sa, _⟩, e1, l1⟩ := Absb?_sat (n := n) a h1 (by omega)
    obtain ⟨⟨mb, sb, _⟩, e2, l2⟩ := Absb?_sat (n := n) b (by omega) (by omega)
    simp at l1 l2
    obtain ⟨⟨m, f, _⟩, e3, l3⟩ := Umul?_sat (n := n) ma mb (by omega) (by omega) (by omega)
    simp at l3
    obtain ⟨⟨o, _⟩, e4, l4⟩ := Smag?_sat (n := n) f sa sb m (by omega) (by omega)
    simp [Imul?, e1, e2, e3, e4] at l4 ⊢; omega

theorem Udv_step?_sat {n} (c : Bit) (t b : Bits) (e : t.len = b.len) (h : t.len + 3 ≤ n) :
    Sat (Udv_step? n c t b) fun r => r.2.1.len = t.len := by
  fuel n
  obtain ⟨⟨nb, _⟩, e1, l1⟩ := Notb?_sat (n := n) b (by omega)
  simp at l1
  obtain ⟨⟨r, o, _⟩, e2, l2⟩ := Addc?_sat (n := n) .k1 t nb (by omega) (by omega)
  obtain ⟨⟨u, _⟩, e3, -⟩ := Cmpu?_sat (n := n) t b e (by omega)
  have hge : ∀ m, C3_ge? (m + 1) .c3_eq = some ⟨.c3ge_eq⟩ := fun _ => rfl
  have hgt : ∀ m, C3_ge? (m + 1) .c3_gt = some ⟨.c3ge_gt⟩ := fun _ => rfl
  have hlt : ∀ m, C3_ge? m .c3_lt = none := fun m => by cases m <;> rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases c <;> cases u <;> simp [Udv_step?, e1, e2, e3, hge, hgt, hlt] at l2 ⊢ <;> omega
theorem Udv?_sat : ∀ {n} (f a b : Bits), 1 ≤ a.len → a.len = b.len → f.len + a.len + 5 ≤ n →
    Sat (Udv? n f a b) fun r => r.1.len = a.len ∧ r.2.1.len = a.len
  | 0, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, .bnil, a, b, _, _, h => by
    obtain ⟨⟨z, _⟩, e1, l1⟩ := Zlike?_sat (n := n) a (by omega)
    simp [Udv?, e1] at l1 ⊢; exact l1
  | n + 1, .bc k f, .bnil, b, h, _, _ => by simp [Bits.len] at h
  | n + 1, .bc k f, .bc x a, b, _, e, h => by
    simp only [Bits.len] at e h ⊢
    obtain ⟨⟨a1, _⟩, e1, l1⟩ := Snoc?_sat (n := n) a .k0 (by omega)
    simp at l1
    obtain ⟨⟨q1, r1, _⟩, e2, l2, l3⟩ := Udv?_sat (n := n) f a1 b (by omega) (by omega) (by omega)
    simp at l2 l3
    obtain ⟨⟨t, c, _⟩, e3, l4⟩ := Addc?_sat (n := n) x r1 r1 rfl (by omega)
    simp at l4
    obtain ⟨⟨d, r, _⟩, e4, l5⟩ := Udv_step?_sat (n := n) c t b (by omega) (by omega)
    obtain ⟨⟨q0, o, _⟩, e5, l6⟩ := Shl1?_sat (n := n) q1 (by omega) (by omega)
    simp at l5 l6
    cases q0 with
    | bnil => simp [Bits.len] at l6; omega
    | bc y q0 =>
      have e6 : Udv_set? n d (.bc y q0) = some ⟨.bc d q0, .udv_set_def⟩ := by fuel n; rfl
      simp [Udv?, e1, e2, e3, e4, e5, e6, Bits.len] at l6 ⊢; omega
theorem Udiv?_sat {n} (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len) (h : 2 * a.len + 6 ≤ n) :
    Sat (Udiv? n a b) fun r => r.1.len = a.len ∧ r.2.1.len = a.len := by
  fuel n
  obtain ⟨⟨q, r, _⟩, e1, l1⟩ := Udv?_sat (n := n) a a b h1 e (by omega)
  simp [Udiv?, e1] at l1 ⊢; exact l1
theorem Sfix?_sat {n} (s : Bit) (a : Bits) (h : a.len + 4 ≤ n) :
    Sat (Sfix? n s a) fun r => r.1.len = a.len := by
  fuel n
  obtain ⟨⟨r, _⟩, e1, l1⟩ := Neg2?_sat (n := n) a (by omega)
  cases s <;> simp [Sfix?, e1] at l1 ⊢; exact l1
theorem Divovf?_sat {n} (x y : Bit) (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 2 ≤ n) :
    Sat (Divovf? n x y a) fun _ => True := by
  fuel n
  obtain ⟨⟨m, _⟩, e1, -⟩ := Msb?_sat (n := n) a h1 (by omega)
  obtain ⟨m', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have t0 : decEq Bit.k0 Bit.k0 = .isTrue rfl := rfl
  have t1 : decEq Bit.k1 Bit.k1 = .isTrue rfl := rfl
  have f0 : decEq Bit.k0 Bit.k1 = .isFalse (by simp) := rfl
  have f1 : decEq Bit.k1 Bit.k0 = .isFalse (by simp) := rfl
  have b0 : Bxor? (m' + 1) .k0 .k1 = some ⟨.k1, .bxor_01⟩ := rfl
  have b1 : Bxor? (m' + 1) .k1 .k0 = some ⟨.k1, .bxor_10⟩ := rfl
  cases x <;> cases y <;> simp [Divovf?, e1, t0, t1, f0, f1, b0, b1]
theorem Idiv?_sat {n} (s : Sgn) (a b : Bits) (h1 : 1 ≤ a.len) (e : a.len = b.len)
    (h : 2 * a.len + 7 ≤ n) :
    Sat (Idiv? n s a b) fun r => r.1.len = a.len ∧ r.2.1.len = a.len := by
  fuel n
  cases s with
  | sg_u =>
    obtain ⟨⟨q, r, _⟩, e1, l1⟩ := Udiv?_sat (n := n) a b h1 e (by omega)
    simp [Idiv?, e1] at l1 ⊢; exact l1
  | sg_s =>
    obtain ⟨⟨ma, sa, _⟩, e1, l1⟩ := Absb?_sat (n := n) a h1 (by omega)
    obtain ⟨⟨mb, sb, _⟩, e2, l2⟩ := Absb?_sat (n := n) b (by omega) (by omega)
    simp at l1 l2
    obtain ⟨⟨q, r, _⟩, e3, l3, l4⟩ := Udiv?_sat (n := n) ma mb (by omega) (by omega) (by omega)
    simp at l3 l4
    obtain ⟨⟨sq, _⟩, e4, -⟩ := Bxor?_sat (n := n) (by omega) sa sb
    obtain ⟨⟨q', _⟩, e5, l5⟩ := Sfix?_sat (n := n) sq q (by omega)
    obtain ⟨⟨r', _⟩, e6, l6⟩ := Sfix?_sat (n := n) sa r (by omega)
    obtain ⟨⟨f, _⟩, e7, -⟩ := Divovf?_sat (n := n) sa sb q (by omega) (by omega)
    simp [Idiv?, e1, e2, e3, e4, e5, e6, e7] at l5 l6 ⊢; omega

theorem Nlt?_sat : ∀ {n} (a b : Num), a.toNat < b.toNat → a.toNat + 1 ≤ n →
    Sat (Nlt? n a b) fun _ => True
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .z, .s b, _, _ => by simp [Nlt?]
  | n + 1, _, .z, h, _ => by simp [Num.toNat] at h
  | n + 1, .s a, .s b, h, h' => by
    obtain ⟨⟨p⟩, e, -⟩ := Nlt?_sat (n := n) a b (by simp [Num.toNat] at h; omega)
      (by simp [Num.toNat] at h'; omega)
    simp [Nlt?, e]
theorem Nlt.lt {a b : Num} (h : Nlt a b) : a.toNat < b.toNat := by
  induction h <;> simp [Num.toNat] at *; omega
theorem Nge?_sat : ∀ {n} (a b : Num), b.toNat ≤ a.toNat → b.toNat + 1 ≤ n →
    Sat (Nge? n a b) fun _ => True
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, _, .z, _, _ => by simp [Nge?]
  | n + 1, .z, .s b, h, _ => by simp [Num.toNat] at h
  | n + 1, .s a, .s b, h, h' => by
    obtain ⟨⟨p⟩, e, -⟩ := Nge?_sat (n := n) a b (by simp [Num.toNat] at h; omega)
      (by simp [Num.toNat] at h'; omega)
    simp [Nge?, e]
theorem Nge.ge {a b : Num} (h : Nge a b) : b.toNat ≤ a.toNat := by
  induction h <;> simp [Num.toNat] at *; omega
theorem Nne?_sat : ∀ {n} (a b : Num), a ≠ b → a.toNat + 1 ≤ n ∨ b.toNat + 1 ≤ n →
    Sat (Nne? n a b) fun _ => True
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .z, .s b, _, _ => by simp [Nne?]
  | n + 1, .s a, .z, _, _ => by simp [Nne?]
  | n + 1, .z, .z, h, _ => absurd rfl h
  | n + 1, .s a, .s b, h, h' => by
    obtain ⟨⟨p⟩, e, -⟩ := Nne?_sat (n := n) a b (fun h2 => h (h2 ▸ rfl))
      (by simp [Num.toNat] at h'; omega)
    simp [Nne?, e]

/-- A shift amount is a number below 2^7, or has a one above bit 6. -/
theorem Bval?_or : ∀ {n} (b : Bits) (p : Num), b.len + 140 ≤ n →
    Sat (Bval? n b p) (fun r => r.1.toNat < 2 ^ (7 - p.toNat)) ∨ Sat (Bigbits? n b p) fun _ => True
  | 0, _, _, h => absurd h (by omega)
  | n + 1, .bnil, p, _ => by simp [Bval?, Num.toNat, Nat.pow_pos]
  | n + 1, .bc x b, p, h => by
    simp only [Bits.len] at h
    by_cases hp : p.toNat < 7
    · obtain ⟨⟨h0⟩, e0, -⟩ := Nlt?_sat (n := n) p (.s (.s (.s (.s (.s (.s (.s .z)))))))
        (by simpa [Num.toNat] using hp) (by omega)
      rcases Bval?_or (n := n) b (.s p) (by omega) with ⟨⟨v, _⟩, e1, l1⟩ | ⟨⟨h1⟩, e1, -⟩
      · left
        have hpow : 2 ^ (7 - p.toNat) = 2 * 2 ^ (7 - (p.toNat + 1)) := by
          rw [show 7 - p.toNat = (7 - (p.toNat + 1)) + 1 by omega, Nat.pow_succ]; omega
        have hle : 2 ^ (7 - (p.toNat + 1)) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [Num.toNat] at l1
        obtain ⟨⟨v2, _⟩, e2, l2⟩ := Nplus?_sat (n := n) v v (by omega)
        obtain ⟨⟨v3, _⟩, e3, l3⟩ := Bitn?_sat (n := n) (by omega) x
        simp only at l2 l3
        obtain ⟨⟨v4, _⟩, e4, l4⟩ := Nplus?_sat (n := n) v3 v2 (by omega)
        simp only at l4
        simp [Bval?, e0, e1, e2, e3, e4]; omega
      · right
        cases x with
        | k0 => simp [Bigbits?, e1]
        | k1 =>
          cases e2 : Nge? n p (.s (.s (.s (.s (.s (.s (.s .z))))))) with
          | none => simp [Bigbits?, e1, e2]
          | some r => cases r; simp [Bigbits?, e1, e2]
    · obtain ⟨⟨h0⟩, e0, -⟩ := Nge?_sat (n := n) p (.s (.s (.s (.s (.s (.s (.s .z)))))))
        (by simp [Num.toNat]; omega) (by simp [Num.toNat]; omega)
      have en : Nlt? n p (.s (.s (.s (.s (.s (.s (.s .z))))))) = none := by
        cases e : Nlt? n p (.s (.s (.s (.s (.s (.s (.s .z))))))) with
        | none => rfl
        | some r => obtain ⟨r⟩ := r; exact absurd r.lt (by simp [Num.toNat]; omega)
      cases x with
      | k1 => right; simp [Bigbits?, e0]
      | k0 =>
        rcases Iszero?_or (n := n) b (by omega) with ⟨⟨h1⟩, e1, -⟩ | ⟨⟨h1⟩, e1, -⟩
        · left; simp [Bval?, en, e0, e1, Num.toNat, Nat.pow_pos]
        · right
          have big : ∀ {n} (b : Bits) (p : Num), Nonzero b → 7 ≤ p.toNat → b.len + 10 ≤ n →
              Sat (Bigbits? n b p) fun _ => True := by
            intro n b p hz
            induction hz generalizing n p with
            | nonzero_here =>
              intro hp h; fuel n
              obtain ⟨⟨h0⟩, e0, -⟩ := Nge?_sat (n := n) p (.s (.s (.s (.s (.s (.s (.s .z)))))))
                (by simpa [Num.toNat] using hp) (by simp [Num.toNat]; omega)
              simp [Bigbits?, e0]
            | nonzero_later _ ih =>
              intro hp h; fuel n
              obtain ⟨⟨h0⟩, e0, -⟩ := ih (n := n) (.s p) (by simp [Num.toNat]; omega)
                (by simp [Bits.len] at h; omega)
              simp [Bigbits?, e0]
          obtain ⟨⟨h2⟩, e2, -⟩ := big (n := n) b (.s p) h1 (by simp [Num.toNat]; omega) (by omega)
          simp [Bigbits?, e2]
theorem Bigbits.big {b : Bits} {p : Num} (h : Bigbits b p) : 8 ≤ b.len + p.toNat := by
  induction h with
  | bigbits_here h => have := h.ge; simp [Num.toNat, Bits.len] at *; omega
  | bigbits_later _ ih => simp [Num.toNat, Bits.len] at *; omega

theorem Shln?_sat : ∀ {n} (k : Num) (a : Bits), 1 ≤ a.len → k.toNat + a.len + 3 ≤ n →
    Sat (Shln? n k a) fun r => r.1.len = a.len
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .z, a, _, _ => by simp [Shln?]
  | n + 1, .s k, a, h1, h => by
    simp only [Num.toNat] at h
    obtain ⟨⟨a1, _, _⟩, e1, l1⟩ := Shl1?_sat (n := n) a h1 (by omega)
    simp at l1
    obtain ⟨⟨r, _⟩, e2, l2⟩ := Shln?_sat (n := n) k a1 (by omega) (by omega)
    simp [Shln?, e1, e2] at l2 ⊢; omega
theorem Shrn?_sat : ∀ {n} (b : Bit) (k : Num) (a : Bits), 1 ≤ a.len → k.toNat + a.len + 3 ≤ n →
    Sat (Shrn? n b k a) fun r => r.1.len = a.len
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, b, .z, a, _, _ => by simp [Shrn?]
  | n + 1, b, .s k, a, h1, h => by
    simp only [Num.toNat] at h
    obtain ⟨⟨a1, _⟩, e1, l1⟩ := Shr1?_sat (n := n) b a h1 (by omega)
    simp at l1
    obtain ⟨⟨r, _⟩, e2, l2⟩ := Shrn?_sat (n := n) b k a1 (by omega) (by omega)
    simp [Shrn?, e1, e2] at l2 ⊢; omega
theorem Fill?_sat {n} (s : Sgn) (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 2 ≤ n) :
    Sat (Fill? n s a) fun _ => True := by
  fuel n
  obtain ⟨⟨m, _⟩, e1, -⟩ := Msb?_sat (n := n) a h1 (by omega)
  cases s <;> simp [Fill?, e1]
theorem Resize?_sat : ∀ {n} (e : Bit) (b : Bits) (w : Num), w.toNat + 1 ≤ n →
    Sat (Resize? n e b w) fun r => r.1.len = w.toNat
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, e, b, .z, _ => by simp [Resize?, Bits.len, Num.toNat]
  | n + 1, e, .bc x b, .s w, h => by
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Resize?_sat (n := n) e b w (by simp [Num.toNat] at h; omega)
    simp [Resize?, e1, Bits.len, Num.toNat] at l1 ⊢; omega
  | n + 1, e, .bnil, .s w, h => by
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Resize?_sat (n := n) e .bnil w (by simp [Num.toNat] at h; omega)
    simp [Resize?, e1, Bits.len, Num.toNat] at l1 ⊢; omega
theorem N2b?_sat : ∀ {n} (w k : Num), w.toNat + k.toNat + 3 ≤ n →
    Sat (N2b? n w k) fun r => r.1.len = w.toNat
  | 0, _, _, h => absurd h (by omega)
  | n + 1, w, .z, h => by
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Zeros?_sat (n := n) w (by omega)
    simp [N2b?, e1] at l1 ⊢; omega
  | n + 1, w, .s k, h => by
    simp only [Num.toNat] at h
    obtain ⟨⟨b, _⟩, e1, l1⟩ := N2b?_sat (n := n) w k (by omega)
    simp at l1
    obtain ⟨⟨z, _⟩, e2, l2⟩ := Zlike?_sat (n := n) b (by omega)
    simp at l2
    obtain ⟨⟨r, _, _⟩, e3, l3⟩ := Addc?_sat (n := n) .k1 b z (by omega) (by omega)
    simp [N2b?, e1, e2, e3] at l3 ⊢; omega
theorem Minq?_sat {n} (a : Bits) (h1 : 1 ≤ a.len) (h : a.len + 3 ≤ n) :
    Sat (Minq? n a) fun _ => True := by
  fuel n
  rcases Ismin?_or (n := n) a h1 (by omega) with ⟨⟨m, _⟩, e1, l1⟩ | ⟨-, ⟨⟨p⟩, e1, -⟩ | ⟨⟨p⟩, e1, -⟩⟩
  · simp at l1; subst l1
    cases e2 : Ismin? n a with
    | none => simp [Minq?, e1, e2]
    | some r => cases r; simp [Minq?, e1, e2]
  · simp [Minq?, e1]
  · cases e2 : Ismin? n a with
    | some r => cases r; simp [Minq?, e1, e2]
    | none =>
      obtain ⟨⟨m, _⟩, e3, -⟩ := Msb?_sat (n := n) a h1 (by omega)
      cases m <;> simp [Minq?, e1, e2, e3]
theorem Lowk?_sat : ∀ {n} (k : Num) (a : Bits), k.toNat ≤ a.len → k.toNat + 1 ≤ n →
    Sat (Lowk? n k a) fun r => r.1.len = k.toNat
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, .z, a, _, _ => by simp [Lowk?, Bits.len, Num.toNat]
  | n + 1, .s k, .bnil, h, _ => by simp [Bits.len, Num.toNat] at h
  | n + 1, .s k, .bc x a, h, h' => by
    simp only [Bits.len, Num.toNat] at h h'
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Lowk?_sat (n := n) k a (by omega) (by omega)
    simp [Lowk?, e1, Bits.len, Num.toNat] at l1 ⊢; omega
theorem Ity_lg?_sat {n} (h : 1 ≤ n) (t) : Sat (Ity_lg? n t) fun r => r.1.toNat ≤ 7 := by
  fuel n; cases t <;> exact ⟨_, rfl, by simp [Num.toNat]⟩
theorem Ityne?_sat {n} (h : 14 ≤ n) (t u : Ity) (e : t ≠ u) : Sat (Ityne? n t u) fun _ => True := by
  fuel n
  have hn : ∀ t : Ity, ∃ k p, Ityn? n t = some ⟨k, p⟩ ∧ k.toNat = t.ctorIdx := by
    intro t; fuel n; cases t <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨k, p, e1, l1⟩ := hn t
  obtain ⟨j, q, e2, l2⟩ := hn u
  have hb : ∀ t : Ity, t.ctorIdx ≤ 11 := by intro t; cases t <;> decide
  have hne : k ≠ j := by
    intro h; subst h; rw [l1] at l2
    cases t <;> cases u <;> first | exact e rfl | exact absurd l2 (by decide)
  obtain ⟨⟨r⟩, e3, -⟩ := Nne?_sat (n := n) k j hne (by have := hb t; omega)
  simp [Ityne?, e1, e2, e3]

end LambdaHoare.Rust.Llbc
