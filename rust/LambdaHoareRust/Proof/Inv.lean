import LambdaHoareRust.EqFacts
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
  [``Iadd, ``Isub, ``Imul, ``Idiv, ``Addc, ``Fa, ``Udiv, ``Cmpu, ``Cmpi, ``N2b, ``Zeros, ``Zlike, ``Vatb, ``Iszero, ``Nonzero, ``Bdec, ``Vlen]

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
    `(tactic| set_option lh.inv.keep $keep in inv_tac [$(base ++ extra),*])

end LambdaHoare.Rust.Proof
