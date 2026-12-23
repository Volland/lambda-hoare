import LambdaHoareRust.EqFacts
import LambdaHoareRust.ExecFn
import LambdaHoareRust.Det

/-!
`rs_inv`: `inv_tac` (`DetTac.lean`) with the forward lemmas every symbolic run needs: numbers and
kinds are not different from themselves, bit arithmetic is not inverted (its facts come from
`Proof/Arith.lean`'s forward lemmas), and an equality test that answers `k1` was given equal
arguments (`EqFacts.lean`). Untrusted: it only builds terms the kernel checks.
-/

namespace LambdaHoare.Rust.Proof
open LambdaHoare.Rust.Llbc

-- @tg: implements:: [[openspec:rs-proof#Relational premises inverted symbolically]]
/-- The bit-arithmetic judgments `rs_inv` and the splits of `lh_rs_wp` never invert: on symbolic
arguments their inversion unfolds bit by bit; their facts come from `Proof/Arith.lean`. -/
def keptJudgments : List Lean.Name :=
  [``Iadd, ``Isub, ``Imul, ``Idiv, ``Addc, ``Fa, ``Udiv, ``Cmpu, ``Cmpi, ``N2b, ``Zeros, ``Zlike, ``Vatb, ``Iszero, ``Nonzero, ``Bdec, ``Vlen, ``Opq]

/-- An opaque call, in two cases: the trace does not answer it, or its head event is this very call
and gives the answer: the event names the arguments' views `bs`, the new values go behind the
arguments `as` themselves. The comparison of the event with the call is never unfolded. -/
theorem _root_.LambdaHoare.Rust.Llbc.Opq.answer {g : Num} {as bs : Val} {fs : Frs} {n : Num} {tr : Trace} {c : Cres}
    (h : Opq g as bs (.st_mk fs n tr) c) : c = .co_env ∨
      ∃ r xs rest o, tr = .tr_cons (.ev g bs r xs) rest ∧ Outs as xs (.st_mk fs n rest) o ∧ Opk r o c := by
  cases h with | opq_head hk he hh =>
  cases hk with
  | call_opaque_env => exact Or.inl rfl
  | call_opaque hp ho =>
    cases hh
    cases he with | evmatch_ev h3 h2 h1 =>
    obtain ⟨rfl, rfl⟩ := Band.k1 h3
    cases Neq.eq1 h1; cases Veq.eq1 h2
    exact Or.inr ⟨_, _, _, _, rfl, ho, hp⟩

/-- Shifts, masks and casts: inverted on literals, where that computes; on symbolic bit strings
their facts come from `Proof/Bitw.lean`. -/
def keptOpen : List Lean.Name := [``Shln, ``Shrn, ``Andb, ``Orb, ``Resize]

/-- `inv_tac` with the default forward lemmas, and any given ones. -/
syntax (name := rsInv) "rs_inv" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| rs_inv $[[$ids,*]]?) => do
    let extra : Array (Lean.TSyntax `ident) := match ids with
      | some ids => ids.getElems
      | none => #[]
    let base : Array (Lean.TSyntax `ident) := #[
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Band.k1, Lean.mkIdent ``LambdaHoare.Rust.Llbc.Neq.eq1,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Veq.eq1, Lean.mkIdent ``LambdaHoare.Rust.Llbc.Nne.irrefl,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kne.irrefl,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Ityne.irrefl,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout2.not_left, Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout2.not_right,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout3.not_1, Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout3.not_2,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout3.not_3, Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout4.not_1,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout4.not_2, Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout4.not_3,
      Lean.mkIdent ``LambdaHoare.Rust.Llbc.Kout4.not_4]
    let keep := Lean.Syntax.mkStrLit (",".intercalate (keptJudgments.map toString))
    let keepOpen := Lean.Syntax.mkStrLit (",".intercalate (keptOpen.map toString))
    `(tactic| set_option lh.inv.keep $keep in set_option lh.inv.keepOpen $keepOpen in
      set_option lh.inv.compute true in inv_tac [$(base ++ extra),*])

end LambdaHoare.Rust.Proof
