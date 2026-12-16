import LHL.Examples.Programs

/-! Facts about the programs' own functions that `using` tactics cite: `factorial`
(`LHL/Examples/Programs.lean:101`).  They mention only the program under test, and their proofs use
`omega` and `factorial`'s equations: both arms accept them. -/

namespace LambdaHoare.Lemmas

open LHL.Examples

/-- `fact(n)` for `n ≤ 0` (with `0 ≤ n`): `1`. -/
theorem factorial_zero_of (w : Int) (h₀ : 0 ≤ w) (h₁ : w ≤ 0) : 1 = factorial w.toNat := by
  obtain rfl : w = 0 := by omega
  rfl

/-- `fact(n) = n * fact(n - 1)` for `0 < n`. -/
theorem factorial_step (w : Int) (h : 0 < w) : w * factorial (w - 1).toNat = factorial w.toNat := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, w = k + 1 := ⟨(w - 1).toNat, by omega⟩
  have h₁ : ((k : Int) + 1 - 1).toNat = k := by omega
  have h₂ : ((k : Int) + 1).toNat = k + 1 := by omega
  rw [h₁, h₂, factorial]

end LambdaHoare.Lemmas
