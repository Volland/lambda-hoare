import Lean

/-!
# `#lh_arm_check`: proofs stay inside their LHL arm

A reimplementation of check C7 of LHL's grader (`grade/LhlCheck.lean:40`, `layerWalk` at
`:206`), whose `lhl-check` is the reference.  The arm file `arms/<arm>.json` of the pinned LHL
package names the arm's scope module and its `proof_forbidden_constants`.  From the theorem, the
walk goes through the submission's own constants (those of the current module and every
`LambdaHoare.*` constant); every library constant it reaches must lie in the import closure of
the scope module or of the modules the theorem's statement mentions, and no own constant may
reference a forbidden constant or a name it prefixes.  Equation lemmas realized on demand count as
their definition's (`realizedOf`, `homeOf`).
-/

namespace LambdaHoare.ArmCheck

open Lean Elab Command Meta

-- @tg: implements:: [[openspec:lh-proof-layer#Proofs stay inside their arm]]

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

/-- `grade/LhlCheck.lean:158`, plus the other lemmas Lean realizes on demand for a definition:
    `congr_simp`, `congr_eq_<n>`, `hcongr_<n>`, `splitter` and `_simp_<n>`. λHoare's test files import more than
    an arm's scope (and each other), so such a lemma may be found in a module outside it
    (`LHL.upd.congr_simp` in `LHL.Lib.Eval`, `LHL.IsEntryState.match_1.congr_eq_2` in another test
    file), where a submission importing the scope alone would realize it in its own module. -/
def isRealizedSuffix (s : String) : Bool :=
  s.startsWith "eq_" || s == "eq_def" || s == "eq_unfold" || s == "induct" ||
    s == "fun_cases" || s == "mutual_induct" || s == "induct_unfolding" || s == "congr_simp" ||
    s.startsWith "congr_eq_" || s.startsWith "hcongr_" || s == "splitter" || s.startsWith "_simp_"

/-- `grade/LhlCheck.lean:166`: `some d` when `n` is a lemma realized for the definition `d` in
    another module (a private realization is read through its user name). A lemma realized in
    `d`'s own module is `d`'s module's anyway: `none`, and the walk treats it as a constant of its
    module (a `thm._simp_1_2` of a proof is the proof's own auxiliary lemma). -/
def realizedOf (env : Environment) (n : Name) : Option Name :=
  let user := (privateToUserName? n).getD n
  match user with
  | .str d s =>
    if isRealizedSuffix s && (env.find? d).isSome &&
        env.getModuleIdxFor? d != env.getModuleIdxFor? n then some d else none
  | _ => none

/-- The module of a constant, `none` for the current module. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- `grade/LhlCheck.lean:174`. -/
def homeOf (env : Environment) (n : Name) : Option Name :=
  match realizedOf env n with
  | some d => moduleOf env d
  | none => moduleOf env n

/-- An arm file. -/
structure Arm where
  arm : String
  scope : Name
  forbidden : Array Name

/-- The LHL package directory (`.lake/packages/LHL` of the workspace). -/
def lhlDir : IO System.FilePath := do
  let cwd ← IO.currentDir
  let mut d := cwd
  for _ in [0:6] do
    let p := d / ".lake" / "packages" / "LHL"
    if ← p.pathExists then return p
    match d.parent with
    | some q => d := q
    | none => break
  throw <| IO.userError s!"lh_arm_check: no .lake/packages/LHL above {cwd}"

def readArm (arm : String) : IO Arm := do
  let path := (← lhlDir) / "arms" / s!"{arm}.json"
  unless ← path.pathExists do throw <| IO.userError s!"lh_arm_check: no arm file {path}"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let scope ← IO.ofExcept (j.getObjValAs? String "scope")
  let fs ← IO.ofExcept (j.getObjValAs? (Array String) "proof_forbidden_constants")
  return { arm, scope := scope.toName, forbidden := fs.map String.toName }

/-- The modules an arm allows a proof of `stmt` to reach: the scope's import closure and that of
    the statement's modules (the program and spec under test). -/
def allowedModules (env : Environment) (a : Arm) (stmt : Expr) : NameSet :=
  let stmtMods := stmt.getUsedConstants.toList.filterMap (homeOf env)
  importClosure env (a.scope :: stmtMods)

/-- A constant of the submission: made in the current module, or a `LambdaHoare` constant. -/
def isOwn (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).isNone || (`LambdaHoare).isPrefixOf n ||
    ((moduleOf env n).map ((`LambdaHoare).isPrefixOf ·)).getD false

/-- The walk of `grade/LhlCheck.lean:206` from `root`: library constants outside `allowed`, and
    pairs (own constant, forbidden constant it references). -/
def layerWalk (env : Environment) (allowed : NameSet) (forbidden : Array Name) (root : Name) :
    Array Name × Array (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  let mut outside := #[]
  let mut uses := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let own := isOwn env n && (realizedOf env n).isNone
    match (if own then env.find? n else none) with
    | some ci =>
      let used := ci.getUsedConstantsAsSet
      for u in used do
        if forbidden.any (·.isPrefixOf u) then uses := uses.push (n, u)
      for u in used do todo := todo.push u
    | none =>
      match homeOf env n with
      | some m => unless allowed.contains m do outside := outside.push n
      | none => outside := outside.push n
  return (outside.qsort Name.lt, uses)

/-- The check of `thm` against `arm`: `none` when it passes, else the offending lines. -/
def check (arm : String) (thm : Name) : CoreM (Option (List String)) := do
  let a ← readArm arm
  let env ← getEnv
  let some ci := env.find? thm | throwError "lh_arm_check: unknown constant {thm}"
  let allowed := allowedModules env a ci.type
  let (outside, uses) := layerWalk env allowed a.forbidden thm
  if outside.isEmpty && uses.isEmpty then return none
  let mods := outside.toList.map fun n =>
    s!"out of scope: {n} ({(homeOf env n).getD `«?»})"
  let fs := uses.toList.map fun (o, f) => s!"forbidden: {f} (used by {o})"
  return some (mods ++ fs)

/-- `#lh_arm_check <arm> <theorem>`: prints `ok <arm> <theorem>` or each offending constant. -/
elab "#lh_arm_check " arm:ident thm:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
  match ← liftCoreM <| check arm.getId.toString n with
  | none => logInfo m!"ok {arm.getId} {thm.getId}"
  | some lines => logInfo m!"{arm.getId} {thm.getId}:\n{"\n".intercalate lines}"

end LambdaHoare.ArmCheck
