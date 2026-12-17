import LambdaHoare.Conc.RG
import LHLConc.Scope.RG
import LHLConc.Bench.ParallelQuickSort

/-!
# Certificate: parallel quicksort (conc-rg)

The lemma library between the `@region` markers is Meta's reference proof
`refs/blogpost/conc-rg/parallelQuickSort.lean` (LHL @1cd8c69, Apache-2.0, Copyright (c) Meta
Platforms, Inc. and affiliates), lines 17–1021, copied unchanged: the list theory, the contracts
`partSpec` and `qsSpec`, the table `Γ` with `Γ_valid`, the threads' proofs `left_rg` and
`right_rg`, `join`, and `main`'s assertions `mPre`, `mPart`, `mFork`. Decision M5 lets a certificate
take lemmas from Meta's reference proofs. After it come three lemmas for `main`'s nodes, each
taken from a branch of the reference's `main_rg`.

`lh_rg` proves `main` from `parallelQuickSort.rg`: the `ite` with the branch preconditions, the
`seq` with the cut `mPart`, and `Valid Γ` by `Γ_valid`; the certificate's `uses` give the
partition call, the fork and the `n ≤ 1` branch.
-/

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL

-- @region begin
open LHL.Conc.Programs LHL.Conc.Programs.ParallelQuickSort

/-! ## From `concurrency/LHLConc/Programs/ParallelQuickSortRG/Model.lean` -/

namespace ParallelQuickSort.RGProof

open LHL LHL.Conc LHL.Conc.RG LHL.Lib

/-! ## Lists at `Int` indices -/

/-- `l[k]` at an `Int` index, `0` outside: `cellOf` on a list. -/
abbrev El (l : List Int) (k : Int) : Int := l[k.toNat]?.getD 0

theorem El_set_self {l : List Int} {k v : Int} (hl : k.toNat < l.length) :
    El (l.set k.toNat v) k = v :=
  getD_set_self hl

theorem El_set_ne {l : List Int} {j k v : Int} (hj : 0 ≤ j) (hk : 0 ≤ k) (h : j ≠ k) :
    El (l.set k.toNat v) j = El l j :=
  getD_set_ne (by omega)

theorem El_of_ge {l : List Int} {k : Int} (h : (l.length : Int) ≤ k) : El l k = 0 :=
  getD_of_le_length (by omega)

/-- Two lists of the same length with the same cells are equal. -/
theorem ext_El {l₁ l₂ : List Int} (hlen : l₁.length = l₂.length)
    (h : ∀ k : Int, 0 ≤ k → k < l₁.length → El l₁ k = El l₂ k) : l₁ = l₂ :=
  ext_getD hlen fun i hi => by
    have := h (i : Int) (by omega) (by omega)
    simpa only [El, Int.toNat_natCast] using this

/-- Swapping two cells: the length, a permutation, the two cells
    exchanged, the others kept. -/
theorem swap_facts {M : List Int} {i j : Int} (h0i : 0 ≤ i) (h0j : 0 ≤ j)
    (hi : i.toNat < M.length) (hj : j.toNat < M.length) :
    let M' := (M.set i.toNat (El M j)).set j.toNat (El M i)
    M'.length = M.length ∧ M'.Perm M ∧ El M' i = El M j ∧ El M' j = El M i ∧
      (∀ k, 0 ≤ k → k ≠ i → k ≠ j → El M' k = El M k) := by
  refine ⟨by simp only [List.length_set], swap_perm hi hj, ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [El_set_self (by simp only [List.length_set]; omega)]
    · rw [El_set_ne h0i h0j hij, El_set_self hi]
  · rw [El_set_self (by simp only [List.length_set]; omega)]
  · intro k h0k hki hkj
    rw [El_set_ne h0k h0j hkj, El_set_ne h0k h0i hki]

/-! ### Agreeing outside a range -/

/-- `X` and `Y` have the same length and the same cells outside `[L, H]`. -/
def Agree (X Y : List Int) (L H : Int) : Prop :=
  X.length = Y.length ∧ ∀ k, 0 ≤ k → (k < L ∨ H < k) → El X k = El Y k

theorem Agree.refl {X : List Int} {L H : Int} : Agree X X L H := ⟨rfl, fun _ _ _ => rfl⟩

theorem Agree.symm {X Y : List Int} {L H : Int} (h : Agree X Y L H) : Agree Y X L H :=
  ⟨h.1.symm, fun k h0 hk => (h.2 k h0 hk).symm⟩

theorem Agree.trans {X Y Z : List Int} {L H : Int} (h₁ : Agree X Y L H) (h₂ : Agree Y Z L H) :
    Agree X Z L H :=
  ⟨h₁.1.trans h₂.1, fun k h0 hk => (h₁.2 k h0 hk).trans (h₂.2 k h0 hk)⟩

/-- Agreeing outside a range, agreeing outside every range around it. -/
theorem Agree.mono {X Y : List Int} {L H L' H' : Int} (h : Agree X Y L' H') (hL : L ≤ L')
    (hH : H' ≤ H) : Agree X Y L H :=
  ⟨h.1, fun k h0 hk => h.2 k h0 (by omega)⟩

/-- The segment `[L, H]` of a list. -/
def seg (l : List Int) (L H : Int) : List Int := (l.take (H + 1).toNat).drop L.toNat

theorem split_seg (l : List Int) {L H : Int} (h : L.toNat ≤ (H + 1).toNat) :
    l = l.take L.toNat ++ (seg l L H ++ l.drop (H + 1).toNat) := by
  rw [seg, ← List.append_assoc]
  conv => lhs; rw [← List.take_append_drop (H + 1).toNat l]
  congr 1
  have : l.take L.toNat = (l.take (H + 1).toNat).take L.toNat := by
    rw [List.take_take]; congr 1; omega
  rw [this, List.take_append_drop]

theorem Agree.take {X Y : List Int} {L H : Int} (h : Agree X Y L H) (h0 : 0 ≤ L) :
    X.take L.toNat = Y.take L.toNat := by
  apply ext_getD (by simp [h.1])
  intro i hi
  rw [getD_take, getD_take]
  split
  · have := h.2 (i : Int) (by omega) (.inl (by omega))
    simpa only [El, Int.toNat_natCast] using this
  · rfl

theorem Agree.drop {X Y : List Int} {L H : Int} (h : Agree X Y L H) :
    X.drop (H + 1).toNat = Y.drop (H + 1).toNat := by
  apply ext_getD (by simp [h.1])
  intro i _
  rw [getD_drop, getD_drop]
  have := h.2 ((H + 1).toNat + i : Nat) (by omega) (.inr (by omega))
  simpa only [El, Int.toNat_natCast] using this

/-- **For lists agreeing outside `[L, H]`, a permutation is one of the
    segment.** -/
theorem perm_iff_seg {X Y : List Int} {L H : Int} (h : Agree X Y L H) (h0 : 0 ≤ L)
    (hLH : L ≤ H + 1) : X.Perm Y ↔ (seg X L H).Perm (seg Y L H) := by
  have hle : L.toNat ≤ (H + 1).toNat := by omega
  conv => lhs; rw [split_seg X hle, split_seg Y hle, h.take h0, h.drop]
  rw [List.perm_append_left_iff, List.perm_append_right_iff]

theorem getD_seg {l : List Int} {L H : Int} {i : Nat} (h0 : 0 ≤ L) :
    (seg l L H)[i]?.getD 0 = if L.toNat + i < (H + 1).toNat then El l (L + i) else 0 := by
  rw [seg, getD_drop, getD_take]
  have : (L + (i : Int)).toNat = L.toNat + i := by omega
  simp only [El, this]

/-- Lists with the same cells on `[L, H]` have the same segment. -/
theorem seg_congr {X Y : List Int} {L H : Int} (h0 : 0 ≤ L)
    (hlen : X.length = Y.length) (h : ∀ k, L ≤ k → k ≤ H → El X k = El Y k) :
    seg X L H = seg Y L H := by
  apply ext_getD (by simp [seg, hlen])
  intro i _
  rw [getD_seg h0, getD_seg h0]
  split
  · exact h _ (by omega) (by omega)
  · rfl

/-- **Every cell of the range comes from the range**, in a permutation
    agreeing outside it. -/
theorem seg_mem {X Y : List Int} {L H k : Int} (hp : X.Perm Y) (h : Agree X Y L H)
    (h0 : 0 ≤ L) (hLH : L ≤ H + 1) (hH : H < X.length) (hk1 : L ≤ k) (hk2 : k ≤ H) :
    ∃ x, L ≤ x ∧ x ≤ H ∧ El X k = El Y x := by
  have hs := (perm_iff_seg h h0 hLH).1 hp
  have hmem : El X k ∈ seg X L H := by
    rw [mem_iff_getD]
    refine ⟨(k - L).toNat, ?_, ?_⟩
    · simp only [seg, List.length_drop, List.length_take]; omega
    · rw [getD_seg h0, ite_eq_left (by omega)]
      congr 1; omega
  obtain ⟨m, hm, hmv⟩ := mem_iff_getD.1 (hs.mem_iff.1 hmem)
  rw [getD_seg h0] at hmv
  simp only [seg, List.length_drop, List.length_take] at hm
  rw [ite_eq_left (by omega)] at hmv
  exact ⟨L + m, by omega, by omega, hmv.symm⟩

/-- **Patching a permutation**: `X'` and `Y'` agree outside `[L, H]` and
    have `X`'s and `Y`'s cells on it, `X` a permutation of `Y` agreeing
    with it outside; then `X'` is a permutation of `Y'`. -/
theorem perm_patch {X Y X' Y' : List Int} {L H : Int} (hp : X.Perm Y) (h : Agree X Y L H)
    (h' : Agree X' Y' L H) (h0 : 0 ≤ L) (hLH : L ≤ H + 1)
    (hX : X'.length = X.length) (hY : Y'.length = Y.length)
    (hXX : ∀ k, L ≤ k → k ≤ H → El X' k = El X k) (hYY : ∀ k, L ≤ k → k ≤ H → El Y' k = El Y k) :
    X'.Perm Y' := by
  rw [perm_iff_seg h' h0 hLH, seg_congr h0 hX hXX, seg_congr h0 hY hYY]
  exact (perm_iff_seg h h0 hLH).1 hp

/-! ### What the procedures leave -/

/-- Sorted on `[L, H]`. -/
def SortedOn (M : List Int) (L H : Int) : Prop :=
  ∀ i j, L ≤ i → i < j → j ≤ H → El M i ≤ El M j

/-- `quickSortRec`'s contract on `[L, H]`: `M` agrees with `A` outside the
    range, is a permutation of `A`, and is sorted on the range. -/
def Done (A M : List Int) (L H : Int) : Prop :=
  Agree M A L H ∧ M.Perm A ∧ SortedOn M L H

/-- Nothing to sort. -/
theorem Done.refl {A : List Int} {L H : Int} (h : H ≤ L) : Done A A L H :=
  ⟨Agree.refl, List.Perm.refl _, fun _ _ _ _ _ => by omega⟩

/-- What the partition of `[L, H]` leaves: the pivot at `P`, a permutation
    agreeing outside the range, the cells of `[L, P)` at most the pivot,
    those of `(P, H]` at least. -/
def PP (L H : Int) (A : List Int) (P : Int) (M : List Int) : Prop :=
  L ≤ P ∧ P ≤ H ∧ Agree M A L H ∧ M.Perm A ∧
    (∀ k, L ≤ k → k < P → El M k ≤ El M P) ∧ (∀ k, P < k → k ≤ H → El M P ≤ El M k)

/-- **The quicksort body's reasoning**: partitioned around `P`, `[L, P)`
    sorted, then `(P, H]` sorted, is `[L, H]` sorted. -/
theorem combine {A A1 A2 A3 : List Int} {L H P : Int} (h0 : 0 ≤ L) (hH : H < A.length)
    (hp : PP L H A P A1) (h2 : Done A1 A2 L (P - 1)) (h3 : Done A2 A3 (P + 1) H) :
    Done A A3 L H := by
  obtain ⟨hLP, hPH, hag1, hp1, hlo, hhi⟩ := hp
  obtain ⟨hag2, hp2, hs2⟩ := h2
  obtain ⟨hag3, hp3, hs3⟩ := h3
  have l1 := hag1.1
  have l2 := hag2.1
  have l3 := hag3.1
  refine ⟨((hag3.mono (by omega) (Int.le_refl _)).trans
    ((hag2.mono (Int.le_refl _) (by omega)).trans hag1)), hp3.trans (hp2.trans hp1), ?_⟩
  have vP : El A3 P = El A1 P := by
    rw [hag3.2 P (by omega) (.inl (by omega)), hag2.2 P (by omega) (.inr (by omega))]
  have vL : ∀ k, L ≤ k → k < P → El A3 k ≤ El A1 P := by
    intro k hk1 hk2
    rw [hag3.2 k (by omega) (.inl (by omega))]
    obtain ⟨x, hx1, hx2, hx⟩ := seg_mem hp2 hag2 h0 (by omega) (by omega) hk1 (by omega)
    rw [hx]; exact hlo x hx1 (by omega)
  have vR : ∀ k, P < k → k ≤ H → El A1 P ≤ El A3 k := by
    intro k hk1 hk2
    obtain ⟨y, hy1, hy2, hy⟩ := seg_mem hp3 hag3 (by omega) (by omega) (by omega) (by omega)
      hk2
    rw [hy, hag2.2 y (by omega) (.inr (by omega))]
    exact hhi y (by omega) hy2
  intro i j hi hij hj
  by_cases hjP : j < P
  · rw [hag3.2 i (by omega) (.inl (by omega)), hag3.2 j (by omega) (.inl (by omega))]
    exact hs2 i j hi hij (by omega)
  · by_cases hPi : P < i
    · exact hs3 i j (by omega) hij hj
    · have hi' : El A3 i ≤ El A1 P := by
        by_cases h : i < P
        · exact vL i hi h
        · rw [show i = P by omega, vP]; exact Int.le_refl _
      have hj' : El A1 P ≤ El A3 j := by
        by_cases h : P < j
        · exact vR j h hj
        · rw [show j = P by omega, vP]; exact Int.le_refl _
      exact Int.le_trans hi' hj'

/-! ## Models -/

/-- The cells of `a` in `[L, H]`, those of `A` elsewhere, `a`'s length. -/
def mix (L H : Int) (a A : List Int) : List Int :=
  (List.range a.length).map fun (k : Nat) =>
    if L ≤ (k : Int) ∧ (k : Int) ≤ H then a[k]?.getD 0 else A[k]?.getD 0

@[simp] theorem mix_length {L H : Int} {a A : List Int} : (mix L H a A).length = a.length := by
  simp [mix]

theorem El_mix {L H : Int} {a A : List Int} {k : Int} (h0 : 0 ≤ k) (hk : k < a.length) :
    El (mix L H a A) k = if L ≤ k ∧ k ≤ H then El a k else El A k := by
  have hk' : k.toNat < a.length := by omega
  simp only [El, mix, List.getElem?_map, List.getElem?_range hk', Option.map_some,
    Option.getD_some]
  have : ((k.toNat : Nat) : Int) = k := by omega
  rw [this]

theorem El_mix_in {L H : Int} {a A : List Int} {k : Int} (h0 : 0 ≤ k) (hL : L ≤ k) (hH : k ≤ H) :
    El (mix L H a A) k = El a k := by
  by_cases hk : k < a.length
  · rw [El_mix h0 hk, ite_eq_left ⟨hL, hH⟩]
  · rw [El_of_ge (by simp; omega), El_of_ge (by omega)]

theorem El_mix_out {L H : Int} {a A : List Int} {k : Int} (h0 : 0 ≤ k) (hk : k < a.length)
    (hout : k < L ∨ H < k) : El (mix L H a A) k = El A k := by
  rw [El_mix h0 hk, ite_eq_right (by omega)]

/-- A model agrees with its base outside its range. -/
theorem mix_agree {L H : Int} {a A : List Int} (hl : a.length = A.length) :
    Agree (mix L H a A) A L H := by
  refine ⟨by simp [hl], fun k h0 hk => ?_⟩
  by_cases hk' : k < a.length
  · exact El_mix_out h0 hk' hk
  · rw [El_of_ge (by simp; omega), El_of_ge (by omega)]

theorem mix_set {L H : Int} {a A : List Int} {k v : Int} (h0 : 0 ≤ k) (hL : L ≤ k) (hH : k ≤ H) :
    mix L H (a.set k.toNat v) A = (mix L H a A).set k.toNat v := by
  apply ext_El (by simp)
  intro j hj0 hj
  simp only [mix_length, List.length_set] at hj
  rw [El_mix hj0 (by simpa using hj)]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left ⟨hL, hH⟩, El_set_self (by omega), El_set_self (by simp; omega)]
  · rw [El_set_ne hj0 h0 hjk, El_set_ne hj0 h0 hjk, El_mix hj0 hj]

/-- The model reads only the length of `a` and its cells in the range. -/
theorem mix_congr {L H : Int} {a a' A : List Int} (hl : a'.length = a.length)
    (h : ∀ k : Int, 0 ≤ k → L ≤ k → k ≤ H → El a' k = El a k) : mix L H a' A = mix L H a A := by
  apply ext_El (by simp [hl])
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk, El_mix h0 (by omega)]
  split
  · exact h k h0 (by omega) (by omega)
  · rfl

/-- The model of the whole array is the array. -/
theorem mix_full {L H : Int} {a A : List Int} (hL : L ≤ 0) (hH : (a.length : Int) ≤ H + 1) :
    mix L H a A = a := by
  apply ext_El (by simp)
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk, ite_eq_left ⟨by omega, by omega⟩]

/-- A model is its base when the range holds the base's cells. -/
theorem mix_eq_of {L H : Int} {a A : List Int} (hl : a.length = A.length)
    (h : ∀ k : Int, 0 ≤ k → L ≤ k → k ≤ H → El a k = El A k) : mix L H a A = A := by
  apply ext_El (by simp [hl])
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk]
  split
  · exact h k h0 (by omega) (by omega)
  · rfl

/-- The model on a sub-range, based on a model, is that model. -/
theorem mix_sub {L H L' H' : Int} {a A : List Int} (hL : L ≤ L') (hH : H' ≤ H) :
    mix L' H' a (mix L H a A) = mix L H a A :=
  mix_eq_of (by simp) fun k h0 h1 h2 => (El_mix_in h0 (by omega) (by omega)).symm

/-- **A callee's model is its caller's**, once the cells of the caller's
    range outside the callee's hold the callee's base `B`, which agrees
    with the caller's base `A` outside the caller's range. -/
theorem mix_frame {L H L' H' : Int} {a B A : List Int} (hL : L ≤ L') (hH : H' ≤ H)
    (hBA : Agree B A L H)
    (hfr : ∀ k : Int, 0 ≤ k → L ≤ k → k ≤ H → (k < L' ∨ H' < k) → El a k = El B k) :
    mix L H a A = mix L' H' a B := by
  apply ext_El (by simp)
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk, El_mix h0 hk]
  by_cases h1 : L' ≤ k ∧ k ≤ H'
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h1]
  · rw [ite_eq_right h1]
    split
    · exact hfr k h0 (by omega) (by omega) (by omega)
    · exact (hBA.2 k h0 (by omega)).symm

/-! ## Relies, guarantees, views -/

abbrev a : GAVar := "a"
abbrev n : GVar := "n"

/-- The rely of a procedure (or a thread) working on `[L, H]`: the length
    of `a` and its cells in the range stay. -/
abbrev Keep (L H : Int) : Act Unit := Act.keepCells a L H

/-- Its guarantee: the length of `a`, its cells outside the range, and `n`
    stay. -/
abbrev Allow (L H : Int) : Act Unit := Act.onlyCells a L H ⊓ Act.varSame n

theorem allow_mono {L H L' H' : Int} (hL : L' ≤ L) (hH : H ≤ H') : Allow L H ≤ Allow L' H' :=
  Act.le_inf (Act.le_trans Act.inf_le_left (Act.onlyCells_mono hL hH)) Act.inf_le_right

/-- A store into the range is allowed. -/
theorem Guar.store_allow {σ : State} {L H k v : Int} (h0 : 0 ≤ k) (h₁ : L ≤ k) (h₂ : k ≤ H) :
    Guar (Allow L H) () σ () (σ.updArr a ((σ.glob.arrs a).set k.toNat v)) :=
  .of_gu ⟨⟨length_set_arr, fun j hj h => cellOf_set_ne hj h0 (by omega)⟩, rfl⟩

/-- The model of a procedure working on `[L, H]` based on `A`. -/
abbrev Mo (L H : Int) (A : List Int) (γ : GlobalState) : List Int := mix L H (γ.arrs a) A

theorem Mo_keep {L H : Int} {A : List Int} {γ γ' : GlobalState} (h : Keep L H () γ () γ') :
    Mo L H A γ' = Mo L H A γ :=
  mix_congr h.1 fun k h0 h1 h2 => h.2 k h0 h1 h2

theorem Mo_store {L H : Int} {A : List Int} {σ : State} {k v : Int} (h0 : 0 ≤ k) (hL : L ≤ k)
    (hH : k ≤ H) :
    Mo L H A (σ.updArr a ((σ.glob.arrs a).set k.toNat v)).glob =
      (Mo L H A σ.glob).set k.toNat v := by
  simp only [Mo, State.updArr, upd, ite_true]
  exact mix_set h0 hL hH

/-- An assertion over the locals and the model. -/
def PA (L H : Int) (A : List Int) (Φ : (Var → Int) → List Int → Prop) : GAssn Unit :=
  fun _ σ => Φ σ.loc (Mo L H A σ.glob)

theorem PA_stable {L H : Int} {A : List Int} {Rl : Act Unit}
    {Φ : (Var → Int) → List Int → Prop} (hRl : Rl ≤ Keep L H) : Stable Rl (PA L H A Φ) := by
  intro g σ g' γ' h hr
  cases g; cases g'
  simp only [PA] at h ⊢
  rw [Mo_keep (hRl _ _ _ _ hr)]
  exact h

/-- A read of `a` in the range is a read of the model. -/
theorem eval_read {L H : Int} {A : List Int} {σ : State} {idx : Expr} {k : Int}
    (hi : evalExpr idx σ = .ok k) (h0 : 0 ≤ k) (hl : k < (σ.glob.arrs a).length) (hL : L ≤ k)
    (hH : k ≤ H) : evalExpr (.aread a idx) σ = .ok (El (Mo L H A σ.glob) k) := by
  rw [evalExpr_aread_of_lt hi h0 (by omega), El_mix_in h0 hL hH]

end ParallelQuickSort.RGProof

/-! ## From `concurrency/LHLConc/Programs/ParallelQuickSortRG/Partition.lean` -/

namespace ParallelQuickSort.RGProof

open LHL LHL.Conc LHL.Conc.RG LHL.Lib

/-! ## Statements over `PA` assertions

The rules of `RG/Rules.lean` for a procedure working on `[L, H]`, its
assertions over its locals and its model. -/

section Rules

variable {F : ProcTable} {Γ : RGTable Unit} {L H : Int} {A : List Int}
  {Φ Ψ : (Var → Int) → List Int → Prop} {R : Option Int → GAssn Unit}

theorem t_lassign {x : Var} {e : Expr}
    (h : ∀ σ, PA L H A Φ () σ → ∃ v, evalExpr e σ = .ok v ∧ Ψ (upd σ.loc x v) (Mo L H A σ.glob)) :
    Triple F Γ (Keep L H) (Allow L H) (PA L H A Φ) (.basic (.lassign x e)) (PA L H A Ψ) R :=
  Triple.lassign (PA_stable (Act.le_refl _)) fun g σ hp => by
    cases g
    obtain ⟨v, hv, hq⟩ := h σ hp
    exact ⟨v, hv, (), Guar.updLocal, hq⟩

theorem t_store {idx val : Expr}
    (h : ∀ σ, PA L H A Φ () σ → ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
      0 ≤ i ∧ L ≤ i ∧ i ≤ H ∧ i.toNat < (Mo L H A σ.glob).length ∧
      Ψ σ.loc ((Mo L H A σ.glob).set i.toNat v)) :
    Triple F Γ (Keep L H) (Allow L H) (PA L H A Φ) (.basic (.store a idx val)) (PA L H A Ψ) R :=
  Triple.store (PA_stable (Act.le_refl _)) fun g σ hp => by
    cases g
    obtain ⟨i, v, hi, hv, h0, h1, h2, hl, hq⟩ := h σ hp
    refine ⟨i, v, hi, hv, h0, by simpa using hl, (), Guar.store_allow h0 h1 h2, ?_⟩
    show Ψ σ.loc (Mo L H A _)
    rw [Mo_store h0 h1 h2]
    exact hq

end Rules

/-! ## The partition's invariants -/

section Partition

variable (L H : Int) (A : List Int)

/-- The parameters. -/
def Base (ℓ : Var → Int) : Prop := ℓ "lo" = L ∧ ℓ "hi" = H

/-- Lomuto's loop invariant: `[L, i]` at most the pivot, `(i, j)` above
    it, nothing outside `[L, H)` moved, a permutation of `A`. -/
def QInv (piv i j : Int) (M : List Int) : Prop :=
  piv = El A H ∧ L - 1 ≤ i ∧ i < j ∧ L ≤ j ∧ j ≤ H ∧
    (∀ k, L ≤ k → k ≤ i → El M k ≤ piv) ∧
    (∀ k, i < k → k < j → piv < El M k) ∧
    (∀ k, 0 ≤ k → (k < L ∨ H ≤ k) → El M k = El A k) ∧
    M.Perm A ∧ M.length = A.length

theorem qinv_init (h1 : L < H) : QInv L H A (El A H) (L - 1) L A :=
  ⟨rfl, by omega, by omega, by omega, by omega, fun k _ _ => by omega,
    fun k _ _ => by omega, fun _ _ _ => rfl, List.Perm.refl _, rfl⟩

variable {L H A}

/-- `a[j] ≤ piv`: swapped down to `a[i]`, `i` raised first. -/
theorem qinv_swap {piv i j : Int} {M : List Int} (hL0 : 0 ≤ L) (hHl : H < A.length)
    (h : QInv L H A piv (i - 1) j M) (hj : j < H) (hle : El M j ≤ piv) :
    QInv L H A piv i (j + 1) ((M.set i.toNat (El M j)).set j.toNat (El M i)) := by
  obtain ⟨e4, e5, e6, e7, e8, z1, z2, out, hp, hl⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := swap_facts (M := M) (i := i) (j := j) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨e4, by omega, by omega, by omega, by omega, ?_, ?_, ?_, g2.trans hp, by rw [g1, hl]⟩
  · intro k hk1 hk2
    by_cases hc : k = i
    · rw [hc, g3]; exact hle
    · rw [g5 k (by omega) hc (by omega)]; exact z1 k hk1 (by omega)
  · intro k hk1 hk2
    by_cases hc : k = j
    · rw [hc, g4]; exact z2 i (by omega) (by omega)
    · rw [g5 k (by omega) (by omega) hc]; exact z2 k (by omega) (by omega)
  · intro k hk0 hk
    rw [g5 k hk0 (by omega) (by omega)]; exact out k hk0 hk

/-- `a[j] > piv`: nothing moves. -/
theorem qinv_skip {piv i j : Int} {M : List Int} (h : QInv L H A piv i j M) (hgt : ¬ El M j ≤ piv) :
    j < H → QInv L H A piv i (j + 1) M := by
  intro hj
  obtain ⟨e4, e5, e6, e7, e8, z1, z2, out, hp, hl⟩ := h
  refine ⟨e4, e5, by omega, by omega, by omega, z1, ?_, out, hp, hl⟩
  intro k hk1 hk2
  by_cases hc : k = j
  · rw [hc]; omega
  · exact z2 k hk1 (by omega)

/-- The pivot swapped into `a[i + 1]`: partitioned around `i + 1`. -/
theorem pp_final {piv i : Int} {M : List Int} (hL0 : 0 ≤ L) (hHl : H < A.length)
    (h : QInv L H A piv i H M) :
    PP L H A (i + 1) ((M.set (i + 1).toNat piv).set H.toNat (El M (i + 1))) := by
  obtain ⟨e4, e5, e6, e7, e8, z1, z2, out, hp, hl⟩ := h
  have hpiv : piv = El M H := by rw [out H (by omega) (.inr (Int.le_refl _))]; exact e4
  rw [hpiv]
  obtain ⟨g1, g2, g3, g4, g5⟩ := swap_facts (M := M) (i := i + 1) (j := H) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨by omega, by omega, ⟨by rw [g1, hl], ?_⟩, g2.trans hp, ?_, ?_⟩
  · intro k hk0 hk
    rw [g5 k hk0 (by omega) (by omega)]; exact out k hk0 (by omega)
  · intro k hk1 hk2
    rw [g3, g5 k (by omega) (by omega) (by omega)]
    have := z1 k hk1 (by omega)
    omega
  · intro k hk1 hk2
    rw [g3]
    by_cases hc : k = H
    · rw [hc, g4]
      have := z2 (i + 1) (by omega) (by omega)
      omega
    · rw [g5 k (by omega) (by omega) hc]
      have := z2 k (by omega) (by omega)
      omega

variable (L H A)

/-! ### The assertions, over the locals `ℓ` and the model `M` -/

def pPre (ℓ : Var → Int) (M : List Int) : Prop := Base L H ℓ ∧ M = A
def pPiv (ℓ : Var → Int) (M : List Int) : Prop := pPre L H A ℓ M ∧ ℓ "piv" = El A H
def pI (ℓ : Var → Int) (M : List Int) : Prop := pPiv L H A ℓ M ∧ ℓ "i" = L - 1
def qI (ℓ : Var → Int) (M : List Int) : Prop :=
  Base L H ℓ ∧ QInv L H A (ℓ "piv") (ℓ "i") (ℓ "j") M
def qBody (ℓ : Var → Int) (M : List Int) : Prop := qI L H A ℓ M ∧ ℓ "j" < H
def qExit (ℓ : Var → Int) (M : List Int) : Prop := qI L H A ℓ M ∧ ¬ ℓ "j" < H
def qV (ℓ : Var → Int) (M : List Int) : Prop := qBody L H A ℓ M ∧ ℓ "v" = El M (ℓ "j")
def qLe (ℓ : Var → Int) (M : List Int) : Prop := qV L H A ℓ M ∧ ℓ "v" ≤ ℓ "piv"
def qGt (ℓ : Var → Int) (M : List Int) : Prop := qV L H A ℓ M ∧ ¬ ℓ "v" ≤ ℓ "piv"
/-- After `i := i + 1`. -/
def qInc (ℓ : Var → Int) (M : List Int) : Prop :=
  Base L H ℓ ∧ QInv L H A (ℓ "piv") (ℓ "i" - 1) (ℓ "j") M ∧ ℓ "j" < H ∧
    ℓ "v" = El M (ℓ "j") ∧ ℓ "v" ≤ ℓ "piv"
def qT (ℓ : Var → Int) (M : List Int) : Prop := qInc L H A ℓ M ∧ ℓ "t" = El M (ℓ "i")
/-- After `a[i] := v`, `M1` the model before it. -/
def qW (ℓ : Var → Int) (M : List Int) : Prop :=
  ∃ M1, qT L H A ℓ M1 ∧ M = M1.set (ℓ "i").toNat (ℓ "v")
/-- Before `j := j + 1`. -/
def qJ (ℓ : Var → Int) (M : List Int) : Prop :=
  Base L H ℓ ∧ QInv L H A (ℓ "piv") (ℓ "i") (ℓ "j" + 1) M
/-- After the loop, `t := a[i + 1]`. -/
def qT1 (ℓ : Var → Int) (M : List Int) : Prop := qExit L H A ℓ M ∧ ℓ "t" = El M (ℓ "i" + 1)
/-- After `a[i + 1] := piv`. -/
def qT2 (ℓ : Var → Int) (M : List Int) : Prop :=
  ∃ M1, qT1 L H A ℓ M1 ∧ M = M1.set (ℓ "i" + 1).toNat (ℓ "piv")
/-- After `a[hi] := t`: partitioned around `i + 1`. -/
def qT3 (ℓ : Var → Int) (M : List Int) : Prop := PP L H A (ℓ "i" + 1) M

end Partition

/-! ## The contract -/

/-- `partition(L, H)`: from the model of `[L, H]` equal to `A`, returns
    a place around which the model is partitioned; never falls off its
    end. -/
def partSpec (L H : Int) (A : List Int) : BodySpec Unit where
  rely := Keep L H
  guar := Allow L H
  pre := PA L H A fun ℓ M => (ℓ "lo" = L ∧ ℓ "hi" = H ∧ M = A) ∧ 0 ≤ L ∧ L < H ∧ H < A.length
  post := fun mv => PA L H A fun _ M => ∃ v, mv = some v ∧ PP L H A v M

theorem partSpec_post_stable {L H : Int} {A : List Int} (mv : Option Int) :
    Stable (partSpec L H A).rely ((partSpec L H A).post mv) :=
  by dsimp only [partSpec]; exact PA_stable (Act.le_refl _)

/-! ## The body -/

section PartitionProof

variable {Γ : RGTable Unit} {L H : Int} {A : List Int}

local macro "loc_simp" : tactic =>
  `(tactic| simp only [upd, Var.mk.injEq, String.reduceEq, ite_true, ite_false] at *)

theorem eval_lo_hi {σ : State} :
    evalExpr (V "lo") σ = .ok (σ.loc "lo") ∧ evalExpr (V "hi") σ = .ok (σ.loc "hi") :=
  ⟨rfl, rfl⟩

/-- The Lomuto loop's body. -/
theorem partLoopBody_rg (hL0 : 0 ≤ L) (hHl : H < A.length) :
    Triple program.table Γ (Keep L H) (Allow L H) (PA L H A (qBody L H A))
      (CMD (("v" ::= LHL.A "a" (V "j")) ;;
        (WHEN (V "v" <=? V "piv") (
          "i" ::= V "i" + 1 ;;
          "t" ::= LHL.A "a" (V "i") ;;
          "a"⟦V "i"⟧ ::= V "v" ;;
          "a"⟦V "j"⟧ ::= V "t") ;;
        "j" ::= V "j" + 1)))
      (PA L H A (qI L H A)) (fun _ => PA L H A fun _ _ => False) := by
  have st : ∀ {Φ}, Stable (Keep L H) (PA L H A Φ) := PA_stable (Act.le_refl _)
  have hlen : ∀ σ : State, (σ.glob.arrs a).length = (Mo L H A σ.glob).length := fun σ => by simp
  refine Triple.seq (M := PA L H A (qV L H A)) ?_ ?_
  · -- v := a[j]
    refine t_lassign fun σ ⟨⟨hb, hq⟩, hj⟩ => ?_
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "j") rfl (by omega)
      (by rw [hlen, hl]; omega) (by omega) (by omega), ?_⟩
    simp only [qV, qBody, qI, Base, QInv] at *
    loc_simp
    exact ⟨⟨⟨hb, hq⟩, hj⟩, trivial⟩
  refine Triple.seq (M := PA L H A (qJ L H A)) ?_ ?_
  · refine Triple.ite (P₁ := PA L H A (qLe L H A)) (P₂ := PA L H A (qGt L H A)) st ?_ ?_ ?_
    · intro g σ hq
      refine ⟨_, rfl, fun hv => ⟨hq, ?_⟩, fun hv => ⟨hq, ?_⟩⟩
      · simpa [IntCmpOp.apply] using hv
      · simpa [IntCmpOp.apply] using hv
    · -- i := i + 1; t := a[i]; a[i] := v; a[j] := t
      refine Triple.seq (M := PA L H A (qInc L H A)) ?_ ?_
      · refine t_lassign fun σ ⟨⟨⟨⟨hb, hq⟩, hj⟩, hv⟩, hle⟩ => ⟨_, rfl, ?_⟩
        simp only [qInc, Base, QInv] at *
        loc_simp
        refine ⟨hb, ?_, hj, hv, hle⟩
        simpa using hq
      refine Triple.seq (M := PA L H A (qT L H A)) ?_ ?_
      · refine t_lassign fun σ ⟨hb, hq, hj, hv, hle⟩ => ?_
        have hq' := hq
        obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
        refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "i") rfl (by omega)
          (by rw [hlen, hl]; omega) (by omega) (by omega), ?_⟩
        simp only [qT, qInc, Base, QInv] at *
        loc_simp
        exact ⟨⟨hb, hq, hj, hv, hle⟩, trivial⟩
      refine Triple.seq (M := PA L H A (qW L H A)) ?_ ?_
      · refine t_store fun σ hp => ?_
        obtain ⟨⟨hb, hq, hj, hv, hle⟩, ht⟩ := hp
        have hq' := hq
        obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
        exact ⟨σ.loc "i", σ.loc "v", rfl, rfl, by omega, by omega, by omega, by rw [hl]; omega,
          Mo L H A σ.glob, ⟨⟨hb, hq, hj, hv, hle⟩, ht⟩, rfl⟩
      · refine t_store fun σ hp => ?_
        obtain ⟨M1, ⟨⟨hb, hq, hj, hv, hle⟩, ht⟩, hM⟩ := hp
        have hq' := hq
        obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
        have hlenM : (Mo L H A σ.glob).length = M1.length := by rw [hM]; simp
        refine ⟨σ.loc "j", σ.loc "t", rfl, rfl, by omega, by omega, by omega,
          by rw [hlenM, hl]; omega, ?_⟩
        show qJ L H A _ _
        rw [hM, hv, ht]
        exact ⟨hb, qinv_swap hL0 hHl hq hj (hv ▸ hle)⟩
    · -- skip
      refine Triple.skip st fun g σ hp => ?_
      obtain ⟨⟨⟨⟨hb, hq⟩, hj⟩, hv⟩, hgt⟩ := hp
      exact ⟨hb, qinv_skip hq (hv ▸ hgt) hj⟩
  · -- j := j + 1
    refine t_lassign fun σ ⟨hb, hq⟩ => ⟨_, rfl, ?_⟩
    simp only [qI, Base] at *
    loc_simp
    exact ⟨hb, hq⟩

/-- **The partition's body** meets every specification `partSpec L H A`. -/
theorem partition_rg (L H : Int) (A : List Int) :
    Triple program.table Γ (partSpec L H A).rely (partSpec L H A).guar (partSpec L H A).pre
      partition.body.toC ((partSpec L H A).post none) (partSpec L H A).post := by
  have st : ∀ {Φ}, Stable (Keep L H) (PA L H A Φ) := PA_stable (Act.le_refl _)
  dsimp only [partSpec]
  by_cases hfacts : 0 ≤ L ∧ L < H ∧ H < A.length
  rotate_left
  · exact Triple.pre Triple.false_pre st fun g σ ⟨_, h⟩ => hfacts h
  obtain ⟨hL0, hLH, hHl⟩ := hfacts
  have hlen : ∀ σ : State, (σ.glob.arrs a).length = (Mo L H A σ.glob).length := fun σ => by simp
  refine Triple.pre (P' := PA L H A (pPre L H A)) ?_ st fun g σ ⟨⟨h1, h2, h3⟩, _⟩ => ⟨⟨h1, h2⟩, h3⟩
  simp only [partition, partitionBody]
  refine Triple.seq (M := PA L H A (pPiv L H A)) ?_ ?_
  · -- piv := a[hi]
    refine t_lassign fun σ ⟨⟨h1, h2⟩, h4⟩ => ?_
    refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "hi") rfl (by omega)
      (by rw [hlen, h4]; omega) (by omega) (by omega), ?_⟩
    simp only [pPiv, pPre, Base] at *
    loc_simp
    exact ⟨⟨⟨h1, h2⟩, h4⟩, by rw [h4, h2]⟩
  refine Triple.seq (M := PA L H A (pI L H A)) ?_ ?_
  · -- i := lo - 1
    refine t_lassign fun σ hp => ⟨_, rfl, ?_⟩
    simp only [pI, pPiv, pPre, Base] at *
    loc_simp
    obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hp
    exact ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, by rw [h1]⟩
  refine Triple.seq (M := PA L H A (qI L H A)) ?_ ?_
  · -- j := lo
    refine t_lassign fun σ hp => ⟨_, rfl, ?_⟩
    simp only [qI, Base] at *
    loc_simp
    obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩ := hp
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [h5, h6, h4, h1]
    exact qinv_init L H A hLH
  refine Triple.seq (M := PA L H A (qExit L H A)) ?_ ?_
  · -- the Lomuto loop
    simp only [partitionLoop]
    refine Triple.whileDo (P₁ := PA L H A (qBody L H A)) st ?_ ?_
    · intro g σ hq
      have hhi : σ.loc "hi" = H := hq.1.2
      refine ⟨_, rfl, fun hv => ⟨hq, ?_⟩, fun hv => ⟨hq, ?_⟩⟩
      · simpa [IntCmpOp.apply, hhi] using hv
      · simpa [IntCmpOp.apply, hhi] using hv
    · exact (partLoopBody_rg hL0 hHl).post (fun _ _ h => h) (fun _ _ _ h => h.elim)
  refine Triple.seq (M := PA L H A (qT1 L H A)) ?_ ?_
  · -- t := a[i + 1]
    refine t_lassign fun σ ⟨⟨hb, hq⟩, hx⟩ => ?_
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "i" + 1) rfl (by omega)
      (by rw [hlen, hl]; omega) (by omega) (by omega), ?_⟩
    simp only [qT1, qExit, qI, Base, QInv] at *
    loc_simp
    exact ⟨⟨⟨hb, hq⟩, hx⟩, trivial⟩
  refine Triple.seq (M := PA L H A (qT2 L H A)) ?_ ?_
  · -- a[i + 1] := piv
    refine t_store fun σ hp => ?_
    obtain ⟨⟨⟨hb, hq⟩, hx⟩, ht⟩ := hp
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    exact ⟨σ.loc "i" + 1, σ.loc "piv", rfl, rfl, by omega, by omega, by omega, by rw [hl]; omega,
      Mo L H A σ.glob, ⟨⟨⟨hb, hq⟩, hx⟩, ht⟩, rfl⟩
  refine Triple.seq (M := PA L H A (qT3 L H A)) ?_ ?_
  · -- a[hi] := t
    refine t_store fun σ hp => ?_
    obtain ⟨M1, ⟨⟨⟨hb, hq⟩, hx⟩, ht⟩, hM⟩ := hp
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    have hj : σ.loc "j" = H := by omega
    have hlenM : (Mo L H A σ.glob).length = M1.length := by rw [hM]; simp
    refine ⟨σ.loc "hi", σ.loc "t", rfl, rfl, by rw [hb.2]; omega, by rw [hb.2]; omega,
      by rw [hb.2]; omega, by rw [hlenM, hl, hb.2]; omega, ?_⟩
    show qT3 L H A _ _
    rw [hM, ht, hb.2]
    rw [hj] at hq
    exact pp_final hL0 hHl hq
  · -- return i + 1
    refine Triple.retv st (fun _ => PA_stable (Act.le_refl _)) fun g σ hp => ⟨_, rfl, _, rfl, hp⟩

end PartitionProof

end ParallelQuickSort.RGProof

/-! ## From `concurrency/LHLConc/Programs/ParallelQuickSortRG.lean` -/

namespace ParallelQuickSort.RGProof

open LHL LHL.Conc LHL.Conc.RG LHL.Lib

/-! ## `quicksort`'s contract and the table -/

/-- `quicksort(L, H)`: from the model of `[L, H]` equal to `A`, ends with
    the model sorted on the range, a permutation of `A`. -/
def qsSpec (L H : Int) (A : List Int) : BodySpec Unit where
  rely := Keep L H
  guar := Allow L H
  pre := PA L H A fun ℓ M => (ℓ "lo" = L ∧ ℓ "hi" = H ∧ M = A) ∧ 0 ≤ L ∧ H < A.length
  post := fun _ => PA L H A fun _ M => Done A M L H

theorem qsSpec_post_stable {L H : Int} {A : List Int} (mv : Option Int) :
    Stable (qsSpec L H A).rely ((qsSpec L H A).post mv) := by
  dsimp only [qsSpec]; exact PA_stable (Act.le_refl _)

/-- The table: each procedure with every range and base. -/
def Γ : RGTable Unit := fun p S =>
  (p = "partition" ∧ ∃ L H A, S = partSpec L H A) ∨ (p = "quicksort" ∧ ∃ L H A, S = qsSpec L H A)

local macro "loc_simp" : tactic =>
  `(tactic| simp only [upd, Var.mk.injEq, String.reduceEq, ite_true, ite_false] at *)

/-! ## The recursive body -/

section Quicksort

variable (L H : Int) (A : List Int)

def sPre (ℓ : Var → Int) (M : List Int) : Prop := ℓ "lo" = L ∧ ℓ "hi" = H ∧ M = A
/-- After `p := partition(lo, hi)`. -/
def sPart (ℓ : Var → Int) (M : List Int) : Prop := ℓ "lo" = L ∧ ℓ "hi" = H ∧ PP L H A (ℓ "p") M
/-- After `quicksort(lo, p - 1)`, `A1` the model before it. -/
def sLeft (ℓ : Var → Int) (M : List Int) : Prop :=
  ℓ "lo" = L ∧ ℓ "hi" = H ∧ ∃ A1, PP L H A (ℓ "p") A1 ∧ Done A1 M L (ℓ "p" - 1)

variable {L H A}

/-- **`quicksort`'s body** meets every specification `qsSpec L H A`, by
    the recursive call rule: its calls read `partSpec` and `qsSpec` from
    the table. -/
theorem quicksort_rg (L H : Int) (A : List Int) :
    Triple program.table Γ (qsSpec L H A).rely (qsSpec L H A).guar (qsSpec L H A).pre
      quicksort.body.toC ((qsSpec L H A).post none) (qsSpec L H A).post := by
  have st : ∀ {Φ}, Stable (Keep L H) (PA L H A Φ) := PA_stable (Act.le_refl _)
  dsimp only [qsSpec]
  by_cases hfacts : 0 ≤ L ∧ H < A.length
  rotate_left
  · exact Triple.pre Triple.false_pre st fun g σ ⟨_, h⟩ => hfacts h
  obtain ⟨hL0, hHl⟩ := hfacts
  refine Triple.pre (P' := PA L H A (sPre L H A)) ?_ st fun g σ ⟨h, _⟩ => h
  simp only [quicksort, quicksortBody]
  refine Triple.ite (P₁ := PA L H A fun ℓ M => sPre L H A ℓ M ∧ L < H)
    (P₂ := PA L H A fun ℓ M => sPre L H A ℓ M ∧ ¬ L < H) st ?_ ?_ ?_
  · -- the test
    intro g σ hp
    have hp' := hp
    obtain ⟨h1, h2, _⟩ := hp'
    refine ⟨_, rfl, fun hv => ⟨hp, ?_⟩, fun hv => ⟨hp, ?_⟩⟩
    · simpa [IntCmpOp.apply, h1, h2] using hv
    · simpa [IntCmpOp.apply, h1, h2] using hv
  · refine Triple.seq (M := PA L H A (sPart L H A)) ?_ (Triple.seq (M := PA L H A (sLeft L H A)) ?_ ?_)
    · -- p := partition(lo, hi): same range, same model
      refine Triple.lcall st fun g σ hp => ?_
      obtain ⟨⟨h1, h2, h3⟩, hlt⟩ := hp
      refine ⟨[L, H], partition, partSpec L H A, by simp [evalArgs, evalExpr, h1, h2], rfl,
        .inl ⟨rfl, L, H, A, rfl⟩, ?_⟩
      refine CallOK.intro ?_ (Act.le_refl _) (Act.le_refl _) ?_
      · exact ⟨⟨rfl, rfl, h3⟩, hL0, hlt, hHl⟩
      · rintro mv g' τ ⟨v, rfl, hpp⟩
        simp only [RetPost.some_some]
        show sPart L H A _ _
        simp only [sPart]
        loc_simp
        exact ⟨h1, h2, hpp⟩
    · -- quicksort(lo, p - 1): base A1, the cells of [p, H] framed
      refine Triple.call st fun g σ hp => ?_
      obtain ⟨h1, h2, hpp⟩ := hp
      have hpp' := hpp
      obtain ⟨hLP, hPH, hag, _, _, _⟩ := hpp'
      have hlenA : (σ.glob.arrs a).length = A.length := by simpa using hag.1
      let P := σ.loc "p"
      let A1 := Mo L H A σ.glob
      refine ⟨[L, P - 1], quicksort, qsSpec L (P - 1) A1, by simp [evalArgs, evalExpr, h1, P,
        IntBinOp.apply], rfl, .inr ⟨rfl, L, P - 1, A1, rfl⟩, ?_⟩
      refine CallOK.framed (fun _ γ => ∀ k, 0 ≤ k → P ≤ k → k ≤ H → El (γ.arrs a) k = El A1 k)
        ?_ (Act.keepCells_mono (Int.le_refl _) (by omega)) (allow_mono (Int.le_refl _) (by omega))
        ?_ ?_ ?_ ?_
      · refine ⟨⟨rfl, rfl, mix_sub (Int.le_refl _) (by omega)⟩, hL0, ?_⟩
        simp only [A1, mix_length]; omega
      · intro k h0 hk1 hk2
        exact (El_mix_in h0 (by omega) hk2).symm
      · intro _ γ _ γ' ⟨_, hc⟩ hf k h0 hk1 hk2
        exact (hc k h0 (by omega) hk2).trans (hf k h0 hk1 hk2)
      · intro _ γ _ γ' ⟨⟨_, hc⟩, _⟩ hf k h0 hk1 hk2
        exact (hc k h0 (by omega)).trans (hf k h0 hk1 hk2)
      · intro mv g' τ hdone hf
        simp only [RetPost.dst_none]
        refine ⟨h1, h2, A1, hpp, ?_⟩
        show Done A1 (Mo L H A τ.glob) L (P - 1)
        have hdone' : Done A1 (Mo L (P - 1) A1 τ.glob) L (P - 1) := hdone
        have hlen : A1.length = (τ.glob.arrs a).length := by
          have := hdone'.1.1; simp only [mix_length] at this; omega
        have e : Mo L H A τ.glob = Mo L (P - 1) A1 τ.glob :=
          mix_frame (Int.le_refl _) (by omega) (mix_agree hlenA)
            fun k h0 hk1 hk2 hk => hf k h0 (by omega) hk2
        rw [e]; exact hdone'
    · -- quicksort(p + 1, hi): base A2, the cells of [L, p] framed
      refine Triple.call st fun g σ hp => ?_
      obtain ⟨h1, h2, A1, hpp, hdone⟩ := hp
      have hpp' := hpp
      obtain ⟨hLP, hPH, hag1, _, _, _⟩ := hpp'
      have hlenM : (σ.glob.arrs a).length = A.length := by
        have := hdone.1.1; have := hag1.1; simp only [mix_length] at *; omega
      let P := σ.loc "p"
      let A2 := Mo L H A σ.glob
      refine ⟨[P + 1, H], quicksort, qsSpec (P + 1) H A2, by simp [evalArgs, evalExpr, h2, P,
        IntBinOp.apply], rfl, .inr ⟨rfl, P + 1, H, A2, rfl⟩, ?_⟩
      refine CallOK.framed (fun _ γ => ∀ k, 0 ≤ k → L ≤ k → k ≤ P → El (γ.arrs a) k = El A2 k)
        ?_ (Act.keepCells_mono (by omega) (Int.le_refl _)) (allow_mono (by omega) (Int.le_refl _))
        ?_ ?_ ?_ ?_
      · refine ⟨⟨rfl, rfl, mix_sub (by omega) (Int.le_refl _)⟩, by omega, ?_⟩
        simp only [A2, mix_length]; omega
      · intro k h0 hk1 hk2
        exact (El_mix_in h0 hk1 (by omega)).symm
      · intro _ γ _ γ' ⟨_, hc⟩ hf k h0 hk1 hk2
        exact (hc k h0 hk1 (by omega)).trans (hf k h0 hk1 hk2)
      · intro _ γ _ γ' ⟨⟨_, hc⟩, _⟩ hf k h0 hk1 hk2
        exact (hc k h0 (by omega)).trans (hf k h0 hk1 hk2)
      · intro mv g' τ hdone2 hf
        simp only [RetPost.dst_none]
        show Done A (Mo L H A τ.glob) L H
        have hdone2' : Done A2 (Mo (P + 1) H A2 τ.glob) (P + 1) H := hdone2
        have e : Mo L H A τ.glob = Mo (P + 1) H A2 τ.glob :=
          mix_frame (by omega) (Int.le_refl _) (mix_agree hlenM)
            fun k h0 hk1 hk2 hk => hf k h0 hk1 (by omega)
        rw [e]
        exact combine hL0 hHl hpp hdone hdone2'
  · -- L ≥ H: nothing to do
    refine Triple.skip st fun g σ ⟨⟨_, _, h3⟩, hge⟩ => ?_
    show Done A (Mo L H A σ.glob) L H
    rw [h3]; exact Done.refl (by omega)

end Quicksort

/-- **The table is valid**: every body meets every specification the
    table gives it, assuming the table (recursion). -/
theorem Γ_valid : Valid program.table Γ := by
  rintro p S (⟨rfl, L, H, A, rfl⟩ | ⟨rfl, L, H, A, rfl⟩)
  · exact ⟨partition, rfl, partSpec_post_stable, partition_rg L H A⟩
  · exact ⟨quicksort, rfl, qsSpec_post_stable, quicksort_rg L H A⟩

/-! ## The two threads

At the fork the array is `A1` and the pivot's place `P`, with
`0 ≤ P < N = |A1|`. -/

section Threads

variable (A1 : List Int) (P N : Int)

/-- The left thread's precondition: its model of `[0, P]` is `A1`. -/
def lPre : GAssn Unit := PA 0 P A1 fun ℓ M => ℓ "p" = P ∧ M = A1

/-- The left thread's post: its side sorted, the pivot's cell kept. -/
def lPost : GAssn Unit := fun _ σ =>
  Done A1 (Mo 0 (P - 1) A1 σ.glob) 0 (P - 1) ∧ El (σ.glob.arrs a) P = El A1 P

/-- The right thread's precondition: its model of `[P + 1, N - 1]` is
    `A1`, and `n = N`. -/
def rPre : GAssn Unit := fun _ σ =>
  σ.loc "p" = P ∧ σ.glob.vars n = N ∧ Mo (P + 1) (N - 1) A1 σ.glob = A1

/-- The right thread's post: its side sorted. -/
def rPost : GAssn Unit := PA (P + 1) (N - 1) A1 fun _ M => Done A1 M (P + 1) (N - 1)

/-- The right thread's rely: its range and `n` stay. -/
abbrev rRely : Act Unit := Keep (P + 1) (N - 1) ⊓ Act.varSame n

variable {A1 P N}

theorem lPost_stable (hP0 : 0 ≤ P) : Stable (Keep 0 P) (lPost A1 P) := by
  rintro _ σ _ γ' ⟨hd, hp⟩ hk
  refine ⟨?_, (hk.2 P hP0 hP0 (Int.le_refl _)).trans hp⟩
  show Done A1 (Mo 0 (P - 1) A1 γ') 0 (P - 1)
  rw [Mo_keep (Act.keepCells_mono (Int.le_refl _) (by omega) _ _ _ _ hk)]; exact hd

theorem rPost_stable : Stable (rRely P N) (rPost A1 P N) :=
  PA_stable Act.inf_le_left

theorem left_rg (hP0 : 0 ≤ P) (hPl : P < A1.length) :
    Triple program.table Γ (Keep 0 P) (Allow 0 (P - 1)) (lPre A1 P) left (lPost A1 P)
      (fun _ => lPost A1 P) := by
  refine Triple.call (PA_stable (Act.le_refl _)) fun g σ hp => ?_
  obtain ⟨h1, h2⟩ := hp
  refine ⟨[0, P - 1], quicksort, qsSpec 0 (P - 1) A1, by simp [evalArgs, evalExpr, h1,
    IntBinOp.apply], rfl, .inr ⟨rfl, 0, P - 1, A1, rfl⟩, ?_⟩
  have hlen : (σ.glob.arrs a).length = A1.length := by
    have := congrArg List.length h2; simpa using this
  have hcell : ∀ k, 0 ≤ k → k ≤ P → El (σ.glob.arrs a) k = El A1 k := fun k h0 hk => by
    have := congrArg (El · k) h2
    rw [El_mix_in h0 h0 hk] at this; exact this
  refine CallOK.framed (fun _ γ => El (γ.arrs a) P = El A1 P) ?_
    (Act.keepCells_mono (Int.le_refl _) (by omega)) (Act.le_refl _) (hcell P hP0 (Int.le_refl _))
    ?_ ?_ ?_
  · refine ⟨⟨rfl, rfl, mix_eq_of hlen fun k h0 _ hk => hcell k h0 (by omega)⟩, Int.le_refl _,
      by omega⟩
  · intro _ γ _ γ' ⟨_, hc⟩ hf
    exact (hc P hP0 hP0 (Int.le_refl _)).trans hf
  · intro _ γ _ γ' ⟨⟨_, hc⟩, _⟩ hf
    exact (hc P hP0 (.inr (by omega))).trans hf
  · intro mv g' τ hdone hf
    simp only [RetPost.dst_none]
    exact ⟨hdone, hf⟩

theorem right_rg (hP0 : 0 ≤ P) (hN : A1.length = N) :
    Triple program.table Γ (rRely P N) (Allow (P + 1) (N - 1)) (rPre A1 P N) right
      (rPost A1 P N) (fun _ => rPost A1 P N) := by
  have st : Stable (rRely P N) (rPre A1 P N) := by
    rintro _ σ _ γ' ⟨h1, h2, h3⟩ ⟨hk, hn⟩
    refine ⟨h1, ?_, ?_⟩
    · exact hn.trans h2
    · show Mo (P + 1) (N - 1) A1 γ' = A1
      rw [Mo_keep hk]; exact h3
  refine Triple.call st fun g σ hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨[P + 1, N - 1], quicksort, qsSpec (P + 1) (N - 1) A1, by simp [evalArgs, evalExpr, h1,
    h2, IntBinOp.apply], rfl, .inr ⟨rfl, P + 1, N - 1, A1, rfl⟩, ?_⟩
  refine CallOK.intro ⟨⟨rfl, rfl, h3⟩, by omega, by omega⟩ Act.inf_le_left (Act.le_refl _) ?_
  intro mv g' τ hdone
  simp only [RetPost.dst_none]
  exact hdone

/-- **The join**: the left side's model `M1`, with the right side patched
    in, is the final array; partitioned at the fork, it is sorted and a
    permutation of the entry array. -/
theorem join {A0 : List Int} {γ : GlobalState} (hN : A0.length = N) (hP0 : 0 ≤ P) (hPN : P < N)
    (hpp : PP 0 (N - 1) A0 P A1)
    (hl : Done A1 (Mo 0 (P - 1) A1 γ) 0 (P - 1)) (hp : El (γ.arrs a) P = El A1 P)
    (hr : Done A1 (Mo (P + 1) (N - 1) A1 γ) (P + 1) (N - 1)) :
    Done A0 (γ.arrs a) 0 (N - 1) := by
  let M1 := Mo 0 (P - 1) A1 γ
  let M2 := Mo (P + 1) (N - 1) A1 γ
  have hlen1 : A1.length = N := by have := hpp.2.2.1.1; omega
  have hlen : (γ.arrs a).length = N := by have := hr.1.1; simp only [mix_length] at this; omega
  have hag : Agree (γ.arrs a) M1 (P + 1) (N - 1) := by
    refine ⟨by simp [M1], fun k h0 hk => ?_⟩
    by_cases hkP : k < P
    · exact (El_mix_in h0 h0 (by omega)).symm
    · by_cases hkN : k < N
      · rw [show k = P by omega, hp]
        exact (El_mix_out hP0 (by omega) (.inr (by omega))).symm
      · rw [El_of_ge (by omega), El_of_ge (by simp [M1]; omega)]
  have hside : ∀ k, P + 1 ≤ k → k ≤ N - 1 → El M2 k = El (γ.arrs a) k := fun k h1 h2 =>
    El_mix_in (by omega) h1 h2
  have h3 : Done M1 (γ.arrs a) (P + 1) (N - 1) := by
    refine ⟨hag, perm_patch hr.2.1 hr.1 hag (by omega) (by omega) (by simp)
      (by simp [M1]; omega) (fun k h1 h2 => (hside k h1 h2).symm)
      (fun k h1 h2 => El_mix_out (by omega) (by omega) (.inr (by omega))), ?_⟩
    intro i j hi hij hj
    rw [← hside i hi (by omega), ← hside j (by omega) hj]
    exact hr.2.2 i j hi hij hj
  exact combine (Int.le_refl _) (by omega) hpp hl h3

end Threads

/-! ## `main` -/

/-- The entry state's facts: `n = N ≥ 0`, `a = A0` of `N` cells. -/
def mPre (σ₀ : State) : GAssn Unit := fun _ σ =>
  σ.glob.arrs a = σ₀.glob.arrs a ∧ σ.glob.vars n = σ₀.glob.vars n ∧ 0 ≤ σ₀.glob.vars n ∧
    (σ₀.glob.arrs a).length = σ₀.glob.vars n

/-- After `main`'s partition, `A0` and `N` the entry state's. -/
def mPart (A0 : List Int) (N : Int) : GAssn Unit := fun _ σ =>
  σ.glob.vars n = N ∧ A0.length = N ∧ 1 < N ∧ PP 0 (N - 1) A0 (σ.loc "p") (σ.glob.arrs a)

/-- At the fork, the array `A1` and the pivot's place `P` named. -/
def mFork (A0 A1 : List Int) (N P : Int) : GAssn Unit := fun _ σ =>
  σ.glob.arrs a = A1 ∧ σ.loc "p" = P ∧ σ.glob.vars n = N ∧ A0.length = N ∧ 1 < N ∧
    PP 0 (N - 1) A0 P A1

/-- Sorted by `El`, `Sorted`. -/
theorem sorted_of {l : List Int} (h : SortedOn l 0 (l.length - 1)) :
    Bench.Textbook.QuickSortRec.Sorted l := by
  unfold Bench.Textbook.QuickSortRec.Sorted
  rw [pairwise_iff_getD]
  intro i j hij hj
  have := h i j (by omega) (by omega) (by omega)
  simpa only [El, Int.toNat_natCast] using this


/-! ## `main`'s nodes, from the reference's `main_rg` -/

/-- `p := partition(0, n - 1)`, `n` framed. -/
theorem m_part_rg {σ₀ : State} {R : Option Int → GAssn Unit} :
    Triple program.table Γ ⊥ ⊤ (fun g σ => mPre σ₀ g σ ∧ 1 < σ₀.glob.vars n)
      (CMD ("p" ::= CALL "partition" [0, G "n" - 1]))
      (mPart (σ₀.glob.arrs a) (σ₀.glob.vars n)) R := by
  let A0 := σ₀.glob.arrs a
  let N := σ₀.glob.vars n
  refine Triple.lcall Stable.bot fun g σ hp => ?_
  obtain ⟨⟨h1, h2, h3, h4⟩, hN⟩ := hp
  refine ⟨[0, N - 1], partition, partSpec 0 (N - 1) A0, by simp [evalArgs, evalExpr, h2,
    IntBinOp.apply, N], rfl, .inl ⟨rfl, 0, N - 1, A0, rfl⟩, ?_⟩
  refine CallOK.framed (fun _ γ => γ.vars n = N) ?_ (Act.bot_le _) (Act.le_top _) h2
    (Act.le_trans (Act.bot_le _) (Act.bot_le _)) ?_ ?_
  · refine ⟨⟨rfl, rfl, ?_⟩, Int.le_refl _, by omega, by simp only [A0]; omega⟩
    show mix 0 (N - 1) (σ.glob.arrs a) A0 = A0
    rw [mix_full (Int.le_refl _) (by rw [h1]; simp only [N] at h4 ⊢; omega), h1]
  · intro _ γ _ γ' ⟨_, hn⟩ hf
    exact hn.trans hf
  · rintro mv g' τ ⟨v, rfl, hpp⟩ hf
    simp only [RetPost.some_some]
    have hlen : (τ.glob.arrs a).length = A0.length := by
      have := hpp.2.2.1.1; simpa using this
    refine ⟨hf, by omega, hN, ?_⟩
    simp only [upd, ite_true]
    have e : Mo 0 (N - 1) A0 τ.glob = τ.glob.arrs a :=
      mix_full (Int.le_refl _) (by rw [hlen]; simp only [A0, N]; omega)
    rw [e] at hpp
    exact hpp

/-- The fork: the array and the pivot's place named, then `left ∥ right`. -/
theorem m_fork_rg {σ₀ : State} :
    Triple program.table Γ ⊥ ⊤ (mPart (σ₀.glob.arrs a) (σ₀.glob.vars n)) (left ∥ right)
      (fun _ => spec.post σ₀) (fun _ _ => spec.post σ₀) := by
  let A0 := σ₀.glob.arrs a
  let N := σ₀.glob.vars n
  refine Triple.pre (P' := fun g σ => ∃ A1 P, mFork A0 A1 N P g σ) ?_ Stable.bot
    fun g σ ⟨h1, h2, h3, h4⟩ => ⟨_, _, rfl, rfl, h1, h2, h3, h4⟩
  refine Triple.exists_pre fun A1 => Triple.exists_pre fun P => ?_
  by_cases hf : A0.length = N ∧ 1 < N ∧ PP 0 (N - 1) A0 P A1
  rotate_left
  · exact Triple.pre Triple.false_pre Stable.bot fun g σ ⟨_, _, _, h4, h5, h6⟩ =>
      hf ⟨h4, h5, h6⟩
  obtain ⟨hN, h1N, hpp⟩ := hf
  have hP0 : 0 ≤ P := hpp.1
  have hPN : P < N := by have := hpp.2.1; omega
  have hlen1 : A1.length = N := by have := hpp.2.2.1.1; omega
  refine Triple.par (left_rg (A1 := A1) hP0 (by omega)) (right_rg hP0 hlen1)
    (lPost_stable hP0) rPost_stable ?_ ?_ (Act.le_top _) Stable.bot ?_ ?_
  · exact Act.bot_sup_le (Act.le_trans Act.inf_le_left
      (Act.onlyCells_le_keepCells (.inr (by omega))))
  · exact Act.bot_sup_le (Act.le_inf (Act.le_trans Act.inf_le_left
      (Act.onlyCells_le_keepCells (.inl (by omega)))) Act.inf_le_right)
  · rintro g σ ⟨h1, h2, h3, _⟩
    refine ⟨⟨h2, ?_⟩, ⟨h2, h3, ?_⟩⟩
    · show mix 0 P (σ.glob.arrs a) A1 = A1
      rw [h1]; exact mix_eq_of rfl fun _ _ _ _ => rfl
    · show mix (P + 1) (N - 1) (σ.glob.arrs a) A1 = A1
      rw [h1]; exact mix_eq_of rfl fun _ _ _ _ => rfl
  · intro g σ ℓ ⟨hl, hp⟩ hr
    have hd := join hN hP0 hPN hpp hl hp hr
    have hlen : (σ.glob.arrs a).length = N := by have := hd.1.1; omega
    refine ⟨sorted_of ?_, hd.2.1⟩
    rw [hlen]; exact hd.2.2

/-- `n ≤ 1`: already sorted. -/
theorem m_skip_rg {σ₀ : State} :
    Triple program.table Γ ⊥ ⊤ (fun g σ => mPre σ₀ g σ ∧ ¬ 1 < σ₀.glob.vars n) (.basic .skip)
      (fun _ => spec.post σ₀) (fun _ _ => spec.post σ₀) := by
  let A0 := σ₀.glob.arrs a
  let N := σ₀.glob.vars n
  refine Triple.skip Stable.bot fun g σ ⟨⟨h1, _, h3, h4⟩, hN⟩ => ?_
  show Bench.Textbook.QuickSortRec.Sorted (σ.glob.arrs a) ∧ (σ.glob.arrs a).Perm A0
  rw [h1]
  refine ⟨sorted_of fun i j hi hij hj => ?_, List.Perm.refl _⟩
  omega

/-- The entry: `mPre` holds at the entry state. -/
theorem m_init {σ₀ : State} (h : spec.pre σ₀) : mPre σ₀ () σ₀ := by
  obtain ⟨h0, hlen⟩ := h
  refine ⟨rfl, rfl, h0, ?_⟩
  show ((σ₀.arr "a").length : Int) = σ₀.gv "n"
  omega

end ParallelQuickSort.RGProof
-- @region end

end LHL.Task

namespace LambdaHoare.Cert.Conc
open LHL LHL.Conc LHL.Conc.RG LambdaHoare.Conc LHL.Task.ParallelQuickSort.RGProof
open LHL.Conc.Programs.ParallelQuickSort (spec program)

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee certificate#Certificate for parallelQuickSort]]
/-- `main`: nodes 0 `ite`, 1 `seq`, 2 the partition call, 3 the fork (4, 5 its threads), 6 `skip`. -/
def parallelQuickSort.rg : RGCert where
  Gh := Unit
  table := Γ
  rely := ⊥
  guar := ⊤
  pre := mPre
  init := fun _ => ()
  branches := fun σ₀ =>
    [(0, fun g σ => mPre σ₀ g σ ∧ 1 < σ₀.glob.vars n, fun g σ => mPre σ₀ g σ ∧ ¬ 1 < σ₀.glob.vars n)]
  cuts := fun σ₀ => [(1, mPart (σ₀.glob.arrs a) (σ₀.glob.vars n))]
  hints := [``Γ_valid, ``m_init, ``mPre, ``IntCmpOp.apply]
  uses := [(2, ``m_part_rg), (3, ``m_fork_rg), (6, ``m_skip_rg)]

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee proof terms#RG proofs are axiom-clean]]
theorem parallelQuickSort_rg : RG.ProgramProvable spec program := by
  lh_rg (cert := parallelQuickSort.rg)

end LambdaHoare.Cert.Conc
