import LambdaHoare.Conc.RG
import conc.gcCoarse.Lib

/-!
# Certificate: the coarse-grained on-the-fly GC (conc-rg)

The lemma library `certs/conc/gcCoarse/Lib.lean` is Meta's reference proof
`refs/blogpost/conc-rg/gcCoarse.lean` (LHL @1cd8c69, Apache-2.0, Copyright (c) Meta Platforms,
Inc. and affiliates), lines 16–2676, copied unchanged: the graph theory, the ghost `Gh`, the
assertions, the guarantees `Gm` and `Gc`, and the proofs of the mutator and of the collector's
three phases. Decision M5 lets a certificate take lemmas from Meta's reference proofs. After it
come `pre_threads` (from the reference, unchanged) and two lemmas for the entry and the fork.

`lh_rg` proves `main` from `gcCoarse.rg`: `Triple.par` with the two thread specs, the collector's
`Triple.whileDo` with `ColPre` as invariant and body precondition, and its two `seq`s, whose
middle assertions the phase lemmas fix; the certificate's `uses` give the mutator and the three
phases (shade, mark, append).
-/

namespace LambdaHoare.Cert.Conc
open LHL LHL.Conc LHL.Conc.RG LambdaHoare.Conc
open LHL.Task.OnTheFlyGC LHL.Task.OnTheFlyGC.CoarseRG
open LHL.Conc.Programs.OnTheFlyGC

/-- `main` (`#lh_rg_nodes gcCoarse`): node 0 `par`, 1 the mutator, 13 the collector's loop,
    14 and 21 its `seq`s, 15 shade, 22 mark, 36 append. -/
def gcCoarse.rg : RGCert where
  Gh := Gh
  table := RGTable.empty
  rely := ⊥
  guar := ⊤
  pre := fun _ g σ => pre σ ∧ Lens σ.glob ∧ g = (NIL, false)
  init := fun _ => (NIL, false)
  threads := fun _ => [⟨Gc, Gm, MutPre, Never⟩, ⟨Gm, Gc, ColPre, Never⟩]
  invs := fun _ => [ColPre]
  branches := fun _ => [(13, ColPre, Never)]
  hints := [``gc_init, ``gc_fork, ``colPre_stable, ``Never]
  uses := [(1, ``mutator_rg), (15, ``shade_rg), (22, ``mark_rg), (36, ``app_rg)]

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee proof terms#RG proofs are axiom-clean]]
theorem gcCoarse_rg : RG.ProgramProvable spec gcCoarse := by
  lh_rg (cert := gcCoarse.rg)

end LambdaHoare.Cert.Conc
