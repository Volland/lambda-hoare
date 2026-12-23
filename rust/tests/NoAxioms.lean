import LambdaHoareRust
import LambdaHoareRust.Main
import StdLib.Contracts
import StdLib.Shared
import S6.Llbc
import Semantics
import Translate.Specs
import Proof.Examples
import Proof.Loops
import Proof.Facts
import Proof.Errors
import Images
import RunTests
import Translate.Clauses
import Proof.Report
import StdLib.Events
import Adler32
import Adler2

/-! No module of the Rust sub-package declares an axiom: every constant of every module below is
looked at in the environment, so `private`, indented and generated ones count too. -/

open Lean

/-- The source files this check covers, as module names: the library, tests, certificates and case
studies.
`tests/Axioms.lean` is not importable by name (Track A has an `Axioms` too), so it runs the command
on itself. -/
def sourceModules : IO (Array Name) := do
  let root := if ← System.FilePath.pathExists "LambdaHoareRust" then "." else "rust"
  let mut out := #[]
  for (dir, inName) in [("LambdaHoareRust", true), ("tests", false), ("certs", false),
      ("case-studies", false)] do
    let base := s!"{root}/{dir}/"
    for f in ← System.FilePath.walkDir s!"{root}/{dir}"
        (fun p => return !["target", ".lake", "std-conformance", "fixtures"].contains (p.fileName.getD "")) do
      let s := f.toString
      if s.endsWith ".lean" then
        let parts := (((s.drop base.length).dropEnd 5).toString.splitOn "/")
        let parts := if inName then dir :: parts else parts
        out := out.push (parts.foldl (fun n p => .str n p) .anonymous)
  return out

/-- The modules that are not this sub-package's: Lean's, ELPI's, LHL's and Track A's. -/
def foreign (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake, `Elpi, `LHL, `LambdaHoare].contains m.getRoot

/-- `#lh_rs_no_axioms`: fail if a module of this sub-package, or the current file, declares an axiom. -/
elab "#lh_rs_no_axioms" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut bad := #[]
  for (n, c) in env.constants.map₁.toList do
    if let .axiomInfo _ := c then
      let some i := env.getModuleIdxFor? n | continue
      unless foreign mods[i.toNat]! do bad := bad.push s!"{n} in {mods[i.toNat]!}"
  for (n, c) in env.constants.map₂.toList do
    if let .axiomInfo _ := c then bad := bad.push s!"{n} in this file"
  unless bad.isEmpty do throwError "axioms declared: {bad}"
  -- the walk is complete only if every source file is imported here
  let missing := (← sourceModules).filter fun m =>
    !mods.contains m && m != env.header.mainModule && m != `Axioms && m != `NoAxioms
  unless missing.isEmpty do throwError "modules this check does not import: {missing}"
  logInfo "no axiom declaration"

-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms#Axiom audit of a case-study theorem]]
/-- info: no axiom declaration -/
#guard_msgs in #lh_rs_no_axioms

-- The walk sees a private axiom of the current file. It is declared in an environment that is thrown
-- away, so this file declares none.
/-- error: axioms declared: [_private.NoAxioms.0.hidden in this file] -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let ty := Lean.Expr.const ``False List.nil
  let decl := Declaration.axiomDecl
    { name := mkPrivateName env `hidden, levelParams := List.nil, type := ty, isUnsafe := false }
  let env' ← Elab.Command.liftCoreM (do addDecl decl; getEnv)
  setEnv env'
  try Elab.Command.elabCommand (← `(command| #lh_rs_no_axioms))
  finally setEnv env
