import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.NestedCountA

/-! The certificate of `nestedCountA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/nestedCountA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.nestedCountA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.NestedCountA

/-- Outer loop: `c = i·m`, `0 ≤ i ≤ n`. -/
def nestedCountA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "c" = σ.loc "i" * σ₀.glob.vars "m"

/-- Inner loop: `c = i·m + j`, `0 ≤ j ≤ m`. -/
def nestedCountA_inv2 : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ σ₀.glob.vars "m" ∧
  σ.loc "c" = σ.loc "i" * σ₀.glob.vars "m" + σ.loc "j"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [nestedCountA_inv, nestedCountA_inv2] })]

end LambdaHoare.Certs.Textbook.nestedCountA
