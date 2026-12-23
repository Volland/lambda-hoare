import LambdaHoareRust.Proof.Plan
import s5_conformance.Image.incr
import s5_conformance.Image.get_or_zero
import s5_conformance.Image.mid
import s5_conformance.Image.get
import s5_conformance.Image.sum_slice
import s5_conformance.Image.max_index
import sum_slice
import max_index

/-!
What the certificates of the six example functions hold, and what they leave to unification: each
`Wp.seq` of a plan needs an intermediate assertion `M`, and none is in a certificate.
-/

namespace LambdaHoare.Rust.Proof.Report
open Lean Meta Elab Command LambdaHoare.Rust.Out.s5_conformance

/-- The loops of a plan. -/
partial def loops : Plan → Nat
  | .leaf _ => 0
  | .seq a b => loops a + loops b
  | .loop _ b => loops b + 1
  | .switch _ ps => (ps.map loops).sum

/-- One line: the function, its plan's inferred assertions and loops, its certificate's entries. -/
def line (f : Name) (cert? : Option Name) : MetaM String := do
  let ns := `LambdaHoare.Rust.Out.s5_conformance ++ f
  let p ← plan (mkConst (ns ++ `table)) (mkConst (ns ++ `id))
  let invs ← match cert? with
    | some c => do
      let e ← whnf (mkConst (`LambdaHoare.Rust.Out.s5_conformance ++ c))
      unless (← whnf (e.getArg! 1)).isAppOf ``Option.none do throwError "{c} has a contract"
      pure (← certInvs e).size
    | none => pure 0
  unless invs == loops p do throwError "{f}: {invs} invariants for {loops p} loops"
  return s!"{f}: {p.seqs} assertions inferred, {loops p} loops, certificate: {invs} invariants"

-- A certificate entry has no field for an intermediate assertion: invariants and a contract only.
/-- info: #[`invs, `contract] -/
#guard_msgs in
#eval show MetaM (Array Name) from return getStructureFields (← getEnv) ``FnAnn

-- @tg: verifies:: [[openspec:rs-proof#Proof plans built in ELPI#No intermediate assertion in any certificate]]
/--
info: incr: 6 assertions inferred, 0 loops, certificate: 0 invariants
get_or_zero: 10 assertions inferred, 0 loops, certificate: 0 invariants
mid: 26 assertions inferred, 0 loops, certificate: 0 invariants
get: 10 assertions inferred, 0 loops, certificate: 0 invariants
sum_slice: 46 assertions inferred, 1 loops, certificate: 1 invariants
max_index: 63 assertions inferred, 1 loops, certificate: 1 invariants
-/
#guard_msgs in
#eval show MetaM Unit from do
  let mut out := #[]
  for (f, c) in [(`incr, none), (`get_or_zero, none), (`mid, none), (`get, none),
      (`sum_slice, some `sum_slice.cert), (`max_index, some `max_index.cert)] do
    out := out.push (← line f c)
  logInfo ("\n".intercalate out.toList)

end LambdaHoare.Rust.Proof.Report
