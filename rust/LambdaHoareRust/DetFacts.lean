import LambdaHoareRust.Llbc

/-!
Facts the uniqueness proofs of `Det.lean` use as forward lemmas (`det_tac [..]`): two rules of a
judgment can look as if they overlap on the same inputs, yet their premises exclude each other.
Each fact here is the reason they do not. Untrusted: kernel-checked like everything else.
-/

namespace LambdaHoare.Rust.Llbc

/-- The last bit `unsnoc` splits off is the most significant bit. -/
theorem Unsnoc.msb {A I : Bits} {L : Bit} (h : Unsnoc A I L) : Msb A L := by
  induction h <;> constructor <;> assumption

/-- The minimum signed value has its most significant bit set. -/
theorem Ismin.msb {A : Bits} (h : Ismin A) : Msb A .k1 := by
  cases h with
  | ismin_def _ h1 => exact Unsnoc.msb h1

/-- `nne` is irreflexive. -/
theorem Nne.irrefl {N : Num} (h : Nne N N) : False := by
  induction N with
  | z => cases h
  | s N ih => cases h with | nne_ss h => exact ih h

/-- A bit string is not both zero and nonzero. -/
theorem Nonzero.not_iszero {A : Bits} (h : Nonzero A) (h' : Iszero A) : False := by
  induction h with
  | nonzero_here => cases h'
  | nonzero_later _ ih => cases h' with | iszero_cons h' => exact ih h'

/-- `nlt` and `nge` exclude each other. -/
theorem Nlt.not_nge {M N : Num} (h : Nlt M N) (h' : Nge M N) : False := by
  induction h with
  | nlt_z => cases h'
  | nlt_s _ ih => cases h' with | nge_s h' => exact ih h'

/-- A zero bit string has no set bit at or above position 7. -/
theorem Iszero.not_bigbits {A : Bits} {P : Num} (h : Iszero A) (h' : Bigbits A P) : False := by
  induction h generalizing P with
  | iszero_nil => cases h'
  | iszero_cons _ ih =>
    cases h' with
    | bigbits_later h' => exact ih h'

/-- A bit string with a value in range has no set bit at or above position 7: `shok_in` and
`shok_big` never both apply. -/
theorem Bval.not_bigbits {A : Bits} {P N : Num} (h : Bval A P N) (h' : Bigbits A P) : False := by
  induction h with
  | bval_nil => cases h'
  | bval_low _ _ _ _ hlt ih =>
    cases h' with
    | bigbits_here hge => exact Nlt.not_nge hlt hge
    | bigbits_later h' => exact ih h'
  | bval_high hz _ =>
    cases h' with
    | bigbits_later h' => exact Iszero.not_bigbits hz h'

/-- No builtin is both a wrapping and an overflow-checking one: `bapp_wrap` and `bapp_ovf` never
both apply. -/
theorem Bwrap.not_bovf {B : Bi} {O O' : Binop} (h : Bwrap B O) (h' : Bovf B O') : False := by
  cases h <;> cases h'

end LambdaHoare.Rust.Llbc
