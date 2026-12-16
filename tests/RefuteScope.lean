import RefuteCheck
import Refute
import RefuteTextbook.T1
import RefuteTextbook.T2
import RefuteTextbook.T3
import RefuteTextbook.T4
import RefuteSplice.ArrayMaxA

/-! Refutations stay in every arm's scope (M2).

1. Every constant a refutation's proof uses (transitively through the auxiliary definitions the
   elaborator made for it) comes from the import closure of `Init`, `LHL.Core`, `LHL.Notation`,
   `LHL.Interp.Sound` and the modules of its statement: no `LambdaHoare` constant, no `Lean`/`Std`
   tactic library, nothing else of LHL.
2. The proof `lh_refute?` prints for `ArrayMaxA` is the one spliced into
   `tests/RefuteSplice/ArrayMaxA.lean`, whose text outside the task markers is LHL's template
   `tasks/textbook/wp/arrayMaxA.lean`; that file imports LHL only, and it checks. -/

namespace LambdaHoare.Test.RefuteScope

open Lean Elab Command Meta

/-- The modules reachable by imports from `roots`. -/
def importClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let names := env.header.moduleNames
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := names.idxOf? m then
      for imp in env.header.moduleData[i]!.imports do
        todo := imp.module :: todo
  return seen

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

-- @tg: implements:: [[openspec:lh-refute#Refutations stay in every arm's scope]]
/-- The constants outside the allowed modules that `thm`'s proof reaches. -/
def audit (env : Environment) (thm : Name) : Except String (List Name) := do
  let some ci := env.find? thm | throw s!"unknown theorem {thm}"
  let stmtMods := ci.type.getUsedConstants.toList.filterMap (moduleOf env)
  let allowed := importClosure env
    ([`Init, `LHL.Core, `LHL.Notation, `LHL.Interp.Sound] ++ stmtMods)
  let some v := ci.value? (allowOpaque := true) | throw s!"{thm} has no value"
  let mut seen : NameSet := ({} : NameSet).insert thm
  let mut todo := v.getUsedConstants.toList
  let mut bad : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let aux := match c with
      | .str p last => (["eq_", "match_", "proof_", "_proof_"].any (fun (q : String) => last.startsWith q)) && (env.find? p).isSome
      | _ => false
    if (thm.isPrefixOf c && c != thm) || aux then
      -- made while elaborating (a matcher, an auxiliary lemma, an equation lemma realized on
      -- demand): its module is wherever it was first asked for, so audit what it uses instead
      if aux then todo := c.getPrefix :: todo
      -- made while elaborating the theorem (a matcher, an auxiliary lemma): follow it
      if let some d := env.find? c then
        todo := d.type.getUsedConstants.toList ++
          ((d.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD [] ++ todo
    else match moduleOf env c with
      | some m => unless allowed.contains m do bad := bad.push c
      | none => bad := bad.push c
  return bad.toList

elab "#lh_audit " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    match audit env thm with
    | .error e => throwError e
    | .ok [] => pure ()
    | .ok bad => throwErrorAt id "{thm} uses constants outside the arm scope: {bad}"

-- @tg: verifies:: [[openspec:lh-refute#Refutations stay in every arm's scope#Constants of a refutation are audited]]
#lh_audit LambdaHoare.Test.Refute.svBug_not_ok LambdaHoare.Test.Refute.divProg_not_ok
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

/-- The audit catches a proof that leaves the scope: this one mentions a λHoare constant. -/
theorem outOfScope : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug :=
  (fun _ => LambdaHoare.Test.Refute.svBug_not_ok) LambdaHoare.Refute.entryMark

/--
error: LambdaHoare.Test.RefuteScope.outOfScope uses constants outside the arm scope: [LambdaHoare.Test.Refute.svBug_not_ok,
 LambdaHoare.Refute.entryMark]
-/
#guard_msgs in
#lh_audit LambdaHoare.Test.RefuteScope.outOfScope

/-- The splice: the printed term, and the template around it. -/
elab "#lh_check_splice" : command => do
  let spliced ← IO.FS.readFile "tests/RefuteSplice/ArrayMaxA.lean"
  let tpl ← IO.FS.readFile ".lake/packages/LHL/tasks/textbook/wp/arrayMaxA.lean"
  let start := "-- !task @start\n"
  let stop := "-- !task @end"
  let parts (s : String) : Option (String × String × String) :=
    match s.splitOn start with
    | [a, rest] => match rest.splitOn stop with
      | [mid, b] => some (a, mid, b)
      | _ => none
    | _ => none
  let some (a1, mid, b1) := parts spliced | throwError "no task markers in the spliced file"
  let some (a0, _, b0) := parts tpl | throwError "no task markers in the template"
  -- the header comment differs; everything from the first import on is the template's
  let fromImport (s : String) := "import" ++ ((s.splitOn "import").drop 1 |> "import".intercalate)
  unless fromImport a1 == fromImport a0 && b1 == b0 do
    throwError "tests/RefuteSplice/ArrayMaxA.lean differs from the template outside the markers"
  let ty ← `(¬ LHL.Holds LHL.Bench.Textbook.ArrayMaxA.spec LHL.Bench.Textbook.ArrayMaxA.program)
  let tac ← `(tacticSeq| lh_refute?)
  let (text, err) ← liftTermElabM (LambdaHoare.Test.runCapture ty tac)
  if let some e := err then throwError e
  let term := ((text.splitOn "lh_refute? proof term:\n").getLast!).trimAscii.toString
  let header := "theorem arrayMaxA_not_ok : ¬ Holds ArrayMaxA.spec ArrayMaxA.program :=\n  "
  unless mid == header ++ term ++ "\n" do
    throwError "the spliced proof is not the one lh_refute? prints:\n{term}"

-- @tg: verifies:: [[openspec:lh-refute#Refutations stay in every arm's scope#A refutation splices into a WP task template]]
#lh_check_splice

end LambdaHoare.Test.RefuteScope
