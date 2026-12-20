import Refute
import RefuteTextbook.Part1
import RefuteTextbook.Part2
import RefuteTextbook.Part3
import RefuteTextbook.Part4
import RefuteScope.ArrayMaxASplice
import LHL.Interp.Entry

/-!
# Refutations stay in every arm's scope

`#lh_scope_audit thm` collects the constants of `thm`'s value, transitively through the auxiliary
lemmas the tactic created (constants of the test modules), and fails naming any constant whose
module is outside the import closure of `Init`, `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound`
and the modules defining the program and spec: the closure `lhl-check` computes for the
refutation entries of LHL's `arms/*.json`. `LHL.Interp.mkEntry`, `not_holds_of_runMain`,
`LHL.Interp.Fast`, `LambdaHoare.*` and `Lean.ofReduceBool` (`native_decide`) are named
explicitly as well.
-/

namespace LambdaHoare.Test.RefuteScope
open Lean Elab Command

/-- The modules imported, transitively, by `roots` (the roots included). -/
def importClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let idx : Std.HashMap Name Nat := env.header.moduleNames.foldl (init := {}) fun m n =>
    m.insert n m.size
  let mut seen : NameSet := {}
  let mut todo := roots
  for _ in [0:100000] do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      if let some i := idx[m]? then
        todo := (env.header.moduleData[i]!.imports.toList.map (·.module)) ++ todo
  return seen

/-- The test modules: their constants are the theorems and the tactic's auxiliary lemmas. -/
def testModules : List Name :=
  [`Refute, `RefuteTextbook.Part1, `RefuteTextbook.Part2, `RefuteTextbook.Part3,
   `RefuteTextbook.Part4, `RefuteScope.ArrayMaxASplice]

def forbidden (n : Name) : Bool :=
  n == `LHL.Interp.mkEntry || n == `LHL.Interp.not_holds_of_runMain ||
  (`LHL.Interp.Fast).isPrefixOf n || (`LambdaHoare).isPrefixOf n || n == `Lean.ofReduceBool

/-- The constants of `thm` outside its arm scope. -/
def audit (env : Environment) (thm : Name) : Except String (Array Name) := do
  let some ci := env.find? thm | throw s!"unknown theorem {thm}"
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  -- the program and spec modules, from the statement `¬ Holds S P`
  let progMods := ci.type.getUsedConstants.toList.filterMap fun n =>
    match modOf n with
    | some m => if (`LHL.Bench).isPrefixOf m || (`LHL.Examples).isPrefixOf m then some m else none
    | none => none
  let allowed := importClosure env ([`Init, `LHL.Core, `LHL.Notation, `LHL.Interp.Sound] ++ progMods)
  let mut bad := #[]
  let mut seen : NameSet := {}
  let mut todo := [thm]
  for _ in [0:1000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if forbidden n && !((modOf n).any testModules.contains) then bad := bad.push n; continue
      match modOf n with
      | none => bad := bad.push n
      | some m =>
        if testModules.contains m then
          if let some c := env.find? n then
            todo := c.type.getUsedConstants.toList ++ (c.value?.map (·.getUsedConstants.toList)).getD [] ++ todo
        else if !allowed.contains m then bad := bad.push n
  return bad

-- @tg: implements:: [[openspec:lh-refute#Refutations stay in every arm's scope]]
elab "#lh_scope_audit " ids:ident* : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for id in ids do
    match audit env id.getId with
    | .error e => throwError e
    | .ok bad =>
      unless bad.isEmpty do
        throwErrorAt id "#lh_scope_audit: {id.getId} uses constants outside its arm scope: {bad.toList}"
    count := count + 1
  logInfo m!"scope: {count}/{ids.size} refutations use only their arm scope"

-- @tg: verifies:: [[openspec:lh-refute#Refutations stay in every arm's scope#Constants of a refutation are audited]]
/-- info: scope: 28/28 refutations use only their arm scope -/
#guard_msgs in
#lh_scope_audit
  LambdaHoare.Test.Refute.svBug_not_ok LambdaHoare.Test.Refute.divProg_not_ok
  LambdaHoare.Test.Refute.noValProg_not_ok LambdaHoare.Test.Refute.arrayMaxBuggy_not_ok
  LambdaHoare.Test.Textbook.absValB_not_ok LambdaHoare.Test.Textbook.arrayMaxA_not_ok
  LambdaHoare.Test.Textbook.averageB_not_ok LambdaHoare.Test.Textbook.binarySearchB_not_ok
  LambdaHoare.Test.Textbook.bubbleSortA_not_ok LambdaHoare.Test.Textbook.bucketizeB_not_ok
  LambdaHoare.Test.Textbook.divModA_not_ok LambdaHoare.Test.Textbook.divSafeB_not_ok
  LambdaHoare.Test.Textbook.gaussSumB_not_ok LambdaHoare.Test.Textbook.insertionSortA_not_ok
  LambdaHoare.Test.Textbook.isqrtB_not_ok LambdaHoare.Test.Textbook.kadaneB_not_ok
  LambdaHoare.Test.Textbook.matElemB_not_ok LambdaHoare.Test.Textbook.max3B_not_ok
  LambdaHoare.Test.Textbook.meanPositiveA_not_ok LambdaHoare.Test.Textbook.naiveMatchB_not_ok
  LambdaHoare.Test.Textbook.nestedCountB_not_ok LambdaHoare.Test.Textbook.parityLoopB_not_ok
  LambdaHoare.Test.Textbook.powFastA_not_ok LambdaHoare.Test.Textbook.reverseInPlaceA_not_ok
  LambdaHoare.Test.Textbook.selectionSortA_not_ok LambdaHoare.Test.Textbook.swapIdxB_not_ok
  LambdaHoare.Test.Textbook.transposeB_not_ok LHL.Task.arrayMaxA_not_ok

-- The checker rejects a forbidden constant (here `LHL.Interp.not_holds_of_runMain` itself).
/--
error: #lh_scope_audit: LHL.Interp.not_holds_of_runMain uses constants outside its arm scope: [LHL.Interp.not_holds_of_runMain]
-/
#guard_msgs in
#lh_scope_audit LHL.Interp.not_holds_of_runMain

-- The term `lh_refute?` prints for `ArrayMaxA`: the one pasted into
-- `RefuteScope/ArrayMaxASplice.lean`.
-- @tg: verifies:: [[openspec:lh-refute#Refutations stay in every arm's scope#A refutation splices into a WP task template]]
/-- info: LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩)) (bad := fun e => @decide _ (by (try dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax]); infer_instance : Decidable (¬ LHL.Spec.post LHL.Bench.Textbook.ArrayMaxA.spec (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) e))) rfl (by refine ⟨_, _, rfl, fun ga => ?_⟩; by_cases h0 : ga = "a"; (subst h0; first | rfl | decide); simp [LHL.Bench.Textbook.ArrayMaxA.program, LHL.findSize, LHL.upd, h0, Ne.symm h0]) (by first | trivial | decide | (dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax]; decide) | (simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> decide) | (simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd]; done) | (simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd] <;> omega)) (fun e h => @of_decide_eq_true _ (by (try dsimp only [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, LHL.Bench.Textbook.ArrayMaxA.IsMax]); infer_instance : Decidable (¬ LHL.Spec.post LHL.Bench.Textbook.ArrayMaxA.spec (⟨⟨LHL.upd (fun _ => 0) "n" 1, LHL.upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩) e)) h) (by decide +kernel) -/
#guard_msgs in
example : ¬ LHL.Holds LHL.Bench.Textbook.ArrayMaxA.spec LHL.Bench.Textbook.ArrayMaxA.program := by
  lh_refute?

end LambdaHoare.Test.RefuteScope
