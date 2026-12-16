import LHL.WP.WPHelpers
import LambdaHoare.WP
import LambdaHoare.Hoare
import LambdaHoare.Audit
import RefuteCheck
import arrayMax
import clampProg
import searchProg

/-! # Certificates

A certificate is an LHL `Annots` value (`certs/`): per procedure a contract and one invariant per
loop, in pre-order, and nothing else. Each test below gives a certificate that differs from the
one in `certs/` in one way, in a namespace of its own so that it is written as the scenario writes
it (`arrayMax.cert`), and checks the message, which comes before any proof is built. -/

/-- An invariant whose definition does not reduce. -/
opaque secretInv : LHL.Vcgen.Inv

namespace LambdaHoare.Tests.Cert

open LHL LHL.Examples LHL.Vcgen

-- @tg: verifies:: [[openspec:lh-certificates#Certificates are LHL Annots values#Wrong type refused]]
#lh_expect_fail ["lh_wp: cert arrayMaxSpec has type LHL.Spec, expected LHL.Vcgen.Annots"] :
    LHL.WP.ProgramProvable arrayMaxSpec arrayMax by
  lh_wp cert:=arrayMaxSpec

namespace Cut
/-- `clamp` with a cut. -/
def clampProg.cert : Annots :=
  [(⟨"clamp"⟩, { spec := clampSpec, cuts := [some (fun _ _ => True)] }),
   (⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩ })]
end Cut

-- @tg: verifies:: [[openspec:lh-certificates#Certificates hold no cuts#A cut is refused]]
#lh_expect_fail ["lh_hoare: clampProg.cert.clamp.cuts[0] is a cut; λHoare certificates hold no intermediate assertion (docs/proof-layer.md#cuts)"] :
    LHL.Hoare.ProgramProvable clampMainSpec clampProg by
  open Cut in lh_hoare cert:=clampProg.cert

namespace NoneCut
/-- `main` with an empty cut: accepted, as LHL's VCGen accepts it. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [LHL.Vcgen.Examples.maxInv],
                cuts := [none] })]
end NoneCut

-- @tg: verifies:: [[openspec:lh-certificates#Certificates hold no cuts#Empty cuts are accepted by VCGen]]
/-- `cuts := [none]` is read like no cut; M4's `tests/Vcgen.lean` checks `lh_vcgen` on it. -/
theorem arrayMax_none_cut : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  open NoneCut in lh_wp cert:=arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

namespace Extra
/-- `main` with two invariants for its one loop. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩,
                invs := [LHL.Vcgen.Examples.maxInv, LHL.Vcgen.Examples.maxInv] })]
end Extra

-- @tg: verifies:: [[openspec:lh-certificates#Invariants are matched to loops in pre-order#Extra invariant reported]]
#lh_expect_fail ["lh_wp: arrayMax.cert.main.invs[1] is unused: main has 1 loop (docs/proof-layer.md#loop-invariants)"] :
    LHL.WP.ProgramProvable arrayMaxSpec arrayMax by
  open Extra in lh_wp cert:=arrayMax.cert

-- @tg: verifies:: [[openspec:lh-certificates#Invariants are matched to loops in pre-order#searchFind has one loop]]
/--
info: find: loops 1, invariants 1, cuts 0, contract returning, inferred: seq 2, conditional 1, leaf 4
main: loops 0, invariants 0, cuts 0, contract ignored (the goal's spec), inferred: seq 2, conditional 1, leaf 4
intermediate assertions in the certificate: 0
-/
#guard_msgs in #lh_cert_audit LambdaHoare.Certs.searchProg.cert searchProg

-- @tg: verifies:: [[openspec:lh-certificates#Certificates are LHL Annots values#arrayMax certificate read]]
/--
info: main: loops 1, invariants 1, cuts 0, contract ignored (the goal's spec), inferred: seq 3, conditional 1, leaf 5
intermediate assertions in the certificate: 0
-/
#guard_msgs in #lh_cert_audit LambdaHoare.Certs.arrayMax.cert arrayMax

namespace Opaque
/-- An invariant that does not reduce. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [secretInv] })]
end Opaque

-- @tg: verifies:: [[openspec:lh-certificates#Certificate content is inlined into proof terms#Irreducible certificate constant refused]]
#lh_expect_fail ["lh_wp: certificate entry arrayMax.cert.main.invs[0] mentions secretInv, which does not reduce into the wp arm scope"] :
    LHL.WP.ProgramProvable arrayMaxSpec arrayMax by
  open Opaque in lh_wp cert:=arrayMax.cert

namespace Arity
/-- `clamp` without the arity check. -/
def clampProg.cert : Annots :=
  [(⟨"clamp"⟩, { spec := clampSpec, arity := false }),
   (⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩ })]
end Arity

-- @tg: verifies:: [[openspec:lh-certificates#Contracts from the certificate#arity false refused]]
#lh_expect_fail ["lh_wp: clampProg.cert.clamp.arity is false; λHoare contracts always carry the arity check (docs/proof-layer.md#contracts)"] :
    LHL.WP.ProgramProvable clampMainSpec clampProg by
  open Arity in lh_wp cert:=clampProg.cert

namespace NoClamp
/-- No entry for `clamp`. -/
def clampProg.cert : Annots := [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩ })]
end NoClamp

-- @tg: verifies:: [[openspec:lh-certificates#Contracts from the certificate#Missing callee contract is named]]
#lh_expect_fail ["lh_wp: no contract for procedure clamp, called in main at call<1>; add (⟨\"clamp\"⟩, …) to clampProg.cert (docs/proof-layer.md#contracts)"] :
    LHL.WP.ProgramProvable clampMainSpec clampProg by
  open NoClamp in lh_wp cert:=clampProg.cert

namespace OtherSpec
/-- `main` with a spec that is not the goal's. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => False, fun _ _ => False⟩, invs := [LHL.Vcgen.Examples.maxInv] })]
end OtherSpec

-- @tg: verifies:: [[openspec:lh-certificates#Contracts from the certificate#main's spec is not read]]
-- @tg: verifies:: [[openspec:lh-certificates#Two-state invariants with the body's entry state#arrayMax invariant mentions the entry array]]
/--
trace: [lh.proof] main.spec ignored: the goal's spec is used
[lh.proof] main: inferred 3 WpD.seq — WP/WP.lean:L127 assertions, 1 conditional and 5 leaf preconditions; 2 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: LHL.evalBExpr
[lh.proof] 7 residual goals, 0 not closed; closed by: omega 3, using 4
-/
#guard_msgs in
set_option trace.lh.proof true in
theorem arrayMax_other_spec : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  open OtherSpec in lh_wp cert:=arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-certificates#Certificate content is inlined into proof terms#maxInv is inlined]]
/-- info: maxInv inlined: true -/
#guard_msgs in
open Lean Elab Command in
run_cmd do
  let some v := (← getEnv).find? `LambdaHoare.Tests.Cert.arrayMax_other_spec |>.bind (·.value? (allowOpaque := true))
    | throwError "no value"
  let cs := v.getUsedConstants
  logInfo m!"maxInv inlined: {!cs.contains ``LHL.Vcgen.Examples.maxInv && !cs.contains `LambdaHoare.Tests.Cert.OtherSpec.arrayMax.cert}"

/-! ## Candidate lists -/

-- @tg: verifies:: [[openspec:lh-certificates#Candidate lists tried by backtracking#Wrong candidate filtered by execution]]
/--
info: lh_wp: main: candidate 2 of 2
---
trace: [lh.proof] LambdaHoare.Certs.arrayMax.candidates[0]: rejected before Lean: main: invs[0] is false at the head of while1, reached from n = 1, a = [-2]
[lh.proof] main.spec ignored: the goal's spec is used
[lh.proof] main: inferred 3 WpD.seq — WP/WP.lean:L127 assertions, 1 conditional and 5 leaf preconditions; 2 obligations left to Lean
[lh.proof] residual goals mention WpD, HoareP, Cmd or evalBExpr: LHL.evalBExpr
[lh.proof] 7 residual goals, 0 not closed; closed by: omega 3, using 4
-/
#guard_msgs in
set_option trace.lh.proof true in
example : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  lh_wp candidates:=LambdaHoare.Certs.arrayMax.candidates using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])

-- @tg: verifies:: [[openspec:lh-certificates#Candidate lists tried by backtracking#No candidate works]]
#lh_expect_fail ["lh_wp: no candidate combination of LambdaHoare.Certs.arrayMax.badCandidates proves the goal",
    "LambdaHoare.Certs.arrayMax.badCandidates[0]: rejected before Lean: main: invs[0] is false at the head of while1",
    "LambdaHoare.Certs.arrayMax.badCandidates[1]: rejected before Lean: main: 0 invariants for 1 loops",
    "execution filter: global scalars in {-2, …, 3}", "fuel 64",
    "This shows nothing about the program: it was not shown incorrect, and no proof was found."] :
    LHL.WP.ProgramProvable arrayMaxSpec arrayMax by
  lh_wp candidates:=LambdaHoare.Certs.arrayMax.badCandidates

end LambdaHoare.Tests.Cert
