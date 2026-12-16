import LHL.Hoare.HoareHelpers
import LambdaHoare.Hoare
import LambdaHoare.Vcgen
import arrayMax
import RefuteCheck

/-! # Structured proof-layer errors

A residual goal no tactic closes is reported with the rule and premise it comes from, its
position (LHL's `while<k>` markers), the certificate entry it is about and the doc section to read.
The failure says nothing about the program: the invariant was too weak, or a tactic too weak. -/

namespace LambdaHoare.Tests.Errors

open LHL LHL.Examples LHL.Vcgen

/-- `maxInv` without `σ.loc "m" ∈ σ₀.glob.arrs "a"`: inductive, but too weak for `m ∈ a` at
    the exit. -/
def weakInv : Inv := fun σ₀ σ =>
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → (σ₀.glob.arrs "a")[k]?.getD 0 ≤ σ.loc "m")

namespace Weak

/-- `certs/arrayMax.lean` with the weak invariant. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [weakInv] })]

end Weak

open Weak

-- @tg: verifies:: [[openspec:lh-proof-layer#Structured proof-layer errors#Too weak invariant for arrayMax]]
#lh_expect_fail ["lh_hoare: failed",
    "rule:     HoareP.whileDo — Hoare/Hoare.lean:L133, premise exit",
    "position: main/while1", "entry:    arrayMax.cert.main.invs[0]",
    "⊢ lh_Q (Exit.ok τ_1)", "tried:    hoare_simp_omega | hoare_arith | omega | simp_all",
    "doc:      docs/proof-layer.md#loop-invariants"] :
    LHL.Hoare.ProgramProvable arrayMaxSpec arrayMax by
  lh_hoare cert:=arrayMax.cert

-- The same failure as JSON (`set_option lh.errors.json true`).
#lh_expect_fail ["\"rule\":\"HoareP.whileDo — Hoare/Hoare.lean:L133\"", "\"premise\":\"exit\"",
    "\"position\":\"main/while1\"", "\"entry\":\"arrayMax.cert.main.invs[0]\"",
    "\"doc\":\"docs/proof-layer.md#loop-invariants\"", "\"more\":0"] :
    LHL.Hoare.ProgramProvable arrayMaxSpec arrayMax by
  set_option lh.errors.json true in lh_hoare cert:=arrayMax.cert

/-- `maxInv` and `m` keeps its first value: true at the loop's entry, not inductive (a later
    element may be larger). -/
def frozenInv : Inv := fun σ₀ σ =>
  LHL.Vcgen.Examples.maxInv σ₀ σ ∧ σ.loc "m" = (σ₀.glob.arrs "a")[0]?.getD 0

namespace Frozen

/-- `certs/arrayMax.lean` with the non-inductive invariant. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [frozenInv] })]

end Frozen

-- @tg: verifies:: [[openspec:lh-vcgen#Structured VCGen errors#Invariant not inductive]]
#lh_expect_fail ["lh_vcgen: failed",
    "rule:     vcj.whileDo — Vcgen/Vcgen.lean:L568, premise inductive",
    "position: main.while1.inductive", "entry:    Frozen.arrayMax.cert.main.invs[0]",
    "tried:    vc_arith | omega | simp_all", "doc:      docs/vcgen.md#loops"] :
    LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax by
  lh_vcgen cert:=Frozen.arrayMax.cert

end LambdaHoare.Tests.Errors
