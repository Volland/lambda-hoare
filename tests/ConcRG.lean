import LambdaHoare
import LHLConc.RG.Tests

/-! `lh_rg`: rely-guarantee proofs from certificates (M6b). Each theorem is a kernel-checked
term of `LHL.Conc.RG.ProgramProvable`, which LHL proves sound for `CHolds`. -/

namespace LambdaHoare.Test.ConcRG
open LHL LHL.Conc LHL.Conc.RG LHL.Conc.RG.Tests LambdaHoare.Conc


def disjointCert : RGCert where
  Gh := Unit
  table := RGTable.empty
  rely := ⊥
  guar := ⊤
  pre := fun _ _ _ => True
  init := fun _ => ()
  threads := fun _ =>
    [⟨Act.varSame "x", Act.varSame "y", fun _ _ => True, fun _ σ => σ.gv "x" = 1⟩,
     ⟨Act.varSame "y", Act.varSame "x", fun _ _ => True, fun _ σ => σ.gv "y" = 2⟩]
  hints := [``Disjoint.spec]

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee proof terms#Disjoint footprints]]
theorem disjoint_ok : RG.ProgramProvable Disjoint.spec Disjoint.prog := by
  lh_rg (cert := disjointCert)

open Locked in
def lockedCert : RGCert where
  Gh := Locked.Gh
  table := RGTable.empty
  rely := ⊥
  guar := ⊤
  pre := fun σ₀ => Start (σ₀.gv "x")
  init := fun _ => ⟨none, 0, 0⟩
  threads := fun σ₀ =>
    [⟨Gu (σ₀.gv "x") true, Gu (σ₀.gv "x") false, At (σ₀.gv "x") false false 0, At (σ₀.gv "x") false false 1⟩,
     ⟨Gu (σ₀.gv "x") false, Gu (σ₀.gv "x") true, At (σ₀.gv "x") true false 0, At (σ₀.gv "x") true false 1⟩]
  cuts := fun σ₀ =>
    [(1, At (σ₀.gv "x") false true 0), (3, At (σ₀.gv "x") false true 1),
     (6, At (σ₀.gv "x") true true 0), (8, At (σ₀.gv "x") true true 1)]
  ghosts := fun _ =>
    [(2, fun g _ => { g with holder := some false }), (4, fun g _ => g.setD false 1), (5, fun g _ => { g with holder := none }),
     (7, fun g _ => { g with holder := some true }), (9, fun g _ => g.setD true 1), (10, fun g _ => { g with holder := none })]
  hints := [``at_stable, ``At, ``Locked.Inv, ``Gu, ``Gh.d, ``Gh.setD, ``Start, ``spec, ``LHL.GlobalState.gv,
    ``LHL.State.gv, ``Cmd.mayRet, ``IntCmpOp.apply, ``LHL.State.updGVar, ``LHL.upd]

-- Lock with a ghost, with the two lock-holding cuts per thread that LHL's `thread_rg` also
-- writes: a cut-free certificate fails, as the inferred weakest precondition is not stable.
theorem locked_ok : RG.ProgramProvable Locked.spec Locked.prog := by
  lh_rg (cert := lockedCert)


end LambdaHoare.Test.ConcRG
