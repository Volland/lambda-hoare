import LambdaHoare
import LHLConc.RG.Tests
import conc.gcCoarse
import conc.parallelQuickSort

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
-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee proof terms#Lock with a ghost]]
theorem locked_ok : RG.ProgramProvable Locked.spec Locked.prog := by
  lh_rg (cert := lockedCert)



/-! ## A compound atomic body

`lh_rg_atomic_body` derives `AtomicPost` through `AtomicPost.of_wp` from a `WpD` derivation
`lh_rg_wpd` builds for a loop-free body; the exits' guarantee and postcondition are left. -/

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee proof terms]]
theorem atomic_body (g : Unit) (σ : State) (h : σ.gv "x" = 0) :
    AtomicPost (fun _ => none) (⊤ : Act Unit) ("x" ::= G "x" + 1 ;; "y" ::= V "x")
      (fun _ σ => σ.loc "y" = 1) (fun _ _ _ => False) g σ := by
  lh_rg_atomic_body g
  · exact Or.inr trivial
  · simp_all [State.updLocal, upd]

/-! ## Failures, on gcCoarse

A certificate that gives the mutator's thread spec only, and one without the shade phase's
lemma, so that `lh_rg` infers the middle assertion of the shade loop's body (node 18,
`ATOMIC (shade i) ;;; i := i + 1`) as the weakest precondition of `i := i + 1`, whose stability
under the mutator's guarantee the closer does not prove. -/

section Failures
open LHL.Conc.Programs.OnTheFlyGC LHL.Task.OnTheFlyGC LHL.Task.OnTheFlyGC.CoarseRG

/-- The mutator's thread spec only. -/
def oneThread : RGCert :=
  { LambdaHoare.Cert.Conc.gcCoarse.rg with threads := fun _ => [⟨Gc, Gm, MutPre, Never⟩] }

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee certificate#Wrong number of thread specs]]
/--
error: lh_rg: Triple.par needs two thread specs per par node: the program has 1 par node(s), so 2 thread specs are expected, and the certificate gives 1
  certificate field: threads
  doc:   docs/lh/conc-rg.md#certificates
-/
#guard_msgs in
example : RG.ProgramProvable spec gcCoarse := by
  lh_rg (cert := oneThread)

/-- No lemma for the shade phase. -/
def noShade : RGCert where
    Gh := Gh
    table := RGTable.empty
    rely := ⊥
    guar := ⊤
    pre := fun _ g σ => pre σ ∧ Lens σ.glob ∧ g = (NIL, false)
    init := fun _ => (NIL, false)
    threads := fun _ => [⟨Gc, Gm, MutPre, Never⟩, ⟨Gm, Gc, ColPre, Never⟩]
    invs := fun _ => [ColPre, ShInv]
    branches := fun _ => [(13, ColPre, Never), (17, ShBody, Shaded)]
    hints := [``gc_init, ``gc_fork, ``colPre_stable, ``Never, ``shAsn_stable]
    uses := [(1, ``mutator_rg), (22, ``mark_rg), (36, ``app_rg)]

-- @tg: verifies:: [[openspec:lh-conc#Rely-guarantee proof terms#Unstable intermediate assertion]]
/--
error: lh_rg: Triple.seq at node 18 left a goal the closer does not prove
  goal:  Stable Gm (Region.wpL Gc (fun g x => g) { name := "i" } (V { name := "i" } + 1) ShInv)
  certificate field: cuts (or a hint lemma in `hints`)
  doc:   docs/lh/conc-rg.md#reading-a-failure
-/
#guard_msgs (substring := true) in
example : RG.ProgramProvable spec gcCoarse := by
  lh_rg (cert := noShade)

end Failures

end LambdaHoare.Test.ConcRG
