import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.KadaneA

/-! The certificate of `kadaneA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/kadaneA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.kadaneA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.KadaneA

/-- The sum of the first `k` elements. -/
def kadaneA_psum (xs : List Int) (k : Nat) : Int := (xs.take k).sum

/-- What the loop knows about `best` (attained by a slice of `a[0..m)`, bounding all
    of them) and `cur` (the same for slices ending at `m`). -/
def kadaneA_P (xs : List Int) (m : Nat) (best cur : Int) : Prop :=
  (∃ j k, j < k ∧ k ≤ m ∧ best = kadaneA_psum xs k - kadaneA_psum xs j) ∧
  (∀ j k, j < k → k ≤ m → kadaneA_psum xs k - kadaneA_psum xs j ≤ best) ∧
  (∃ j, j < m ∧ cur = kadaneA_psum xs m - kadaneA_psum xs j) ∧
  (∀ j, j < m → kadaneA_psum xs m - kadaneA_psum xs j ≤ cur)

/-- The loop invariant: globals unchanged, `1 ≤ i ≤ n`, and `kadaneA_P` at `i`. -/
def kadaneA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  kadaneA_P (σ₀.glob.arrs "a") (σ.loc "i").toNat (σ.loc "best") (σ.loc "cur")

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [kadaneA_inv] })]

end LambdaHoare.Certs.Textbook.kadaneA
