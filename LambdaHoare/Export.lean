import LambdaHoare.Vcgen
import LambdaHoare.Hoare
import LambdaHoare.WP
import LambdaHoare.ArmCheck

/-!
# `lh_export`: λHoare's proofs as LHL task regions

`lh_export template:="…/tasks/textbook/hoare/arrayMaxB.lean" lh_hoare cert:=x.cert` runs the
λHoare tactic with `lh.export` set, so the driver records the tactic script it executes
(`LambdaHoare/Proof.lean` `exportStore`): the split per procedure, the `let`/`change` lines binding
each body's locals, one `refine` with the term ELPI built (every intermediate assertion written
out), and the residual tactic.  `lh_export` assembles the task region:

1. the region preamble, copied from `LambdaHoare/Region/Tactics.lean` (and
   `LambdaHoare/Region/Vcgen.lean` for VCGen) between its `@region` markers;
2. every definition the script names that is outside the template's import closure (a
   certificate's invariant, a λHoare helper), printed as a definition of the region, renamed
   `lhx_<k>`;
3. the template's `_ok` statement, copied from the template, and the script.

Before printing, it refuses a proof that reaches one of the arm's `proof_forbidden_constants`.
It then splices the region into the template and elaborates the result with a fresh `lean`
process, under the template's own header, checking `#print axioms` of the theorem; it fails with
the first failing line if any of that fails.
The grader (`bench/run_lhl_tasks.py`) is the only judge; this round trip only keeps a broken
region from reaching it.  Decision "Export prints scripts with explicit intermediate assertions".
-/

namespace LambdaHoare.Export

open Lean Meta Elab Tactic LambdaHoare.Proof LambdaHoare.ArmCheck

-- @tg: implements:: [[openspec:lh-bench#Proof export within the arm scope]]

register_option lh.export.inject : String := {
  defValue := ""
  descr := "tests only: a fault injected into the export (`break-refine`: a broken script, to check the round trip; `forbidden:<constant>`: the constant planted in the proof, to check the refusal)"
}

/-- Numbers the `lh_export` runs of one process (`lh.export.id`). -/
initialize exportCounter : IO.Ref Nat ← IO.mkRef 0

register_option lh.export.quiet : Bool := {
  defValue := false
  descr := "lh_export: do not print the region (it is still written to `out`)"
}

/-- The text between `-- @region begin` and `-- @region end` of a λHoare source file. -/
def regionText (rel : String) : IO String := do
  let cwd ← IO.currentDir
  let mut d := cwd
  for _ in [0:6] do
    let p := d / rel
    if ← p.pathExists then
      let t ← IO.FS.readFile p
      let parts := t.splitOn "-- @region begin\n"
      let some rest := parts[1]? | throw <| IO.userError s!"lh_export: no @region in {rel}"
      let some body := (rest.splitOn "-- @region end").head? | throw <| IO.userError s!"lh_export: no @region end in {rel}"
      return body.trimAsciiEnd.toString ++ "\n"
    match d.parent with
    | some q => d := q
    | none => break
  throw <| IO.userError s!"lh_export: cannot find {rel} above {cwd}"

/-- The task region markers (LHL `docs/PROTOCOL.md` §2). -/
def startMarker := "-- !task @start"
def endMarker := "-- !task @end"

/-- The template's parts: before the region, the region, after it. -/
def splitTemplate (t : String) : Except String (String × String × String) := do
  match t.splitOn (startMarker ++ "\n") with
  | [pre, rest] =>
    match rest.splitOn endMarker with
    | [region, post] => return (pre, region, post)
    | _ => throw "the template has no single `-- !task @end`"
  | _ => throw "the template has no single `-- !task @start`"

/-- The `_ok` statement of the template's region: `theorem <bench>_ok : … := by`. -/
def okStatement (region : String) : Except String (String × String) := do
  let some s := (region.splitOn "theorem ").find? fun s =>
      let nm := (s.splitOn " ").head!
      nm.endsWith "_ok" && !nm.endsWith "_not_ok"
    | throw "the template region has no `_ok` theorem"
  let some stmt := (s.splitOn ":= by").head? | throw "the `_ok` theorem has no `:= by`"
  return ((s.splitOn " ").head!, s!"theorem {stmt.trimAsciiEnd.toString} := by")

/-- The modules a template imports. -/
def templateImports (t : String) : Array Name :=
  (t.splitOn "\n").foldl (init := #[]) fun acc l =>
    if l.startsWith "import " then acc.push (l.drop 7).trimAscii.toString.toName else acc

/-- Characters that continue an identifier. -/
def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'

/-- Replace each occurrence of `old` in `s` that is a whole identifier by `new`. -/
def replaceIdent (s old new : String) : String := Id.run do
  let parts := s.splitOn old
  let mut out := parts.head!
  for p in parts.tail! do
    let before := out.toList.getLast?.map identChar |>.getD false
    let after := p.toList.head?.map (fun c => c.isAlphanum || c == '_' || c == '\'') |>.getD false
    out := out ++ (if before || after then old else new) ++ p
  return out

/-- The rule an application of a forbidden constant sits under: the innermost LHL or λHoare rule
    applied around it (`LHL.Hoare.strengthen`, `LHL.WP.WpD.seq`, …), for the error. -/
partial def ruleAround (forbidden : Name → Bool) (rule : Name) (e : Expr) : Option (Name × Name) :=
  match e with
  | .const c _ => if forbidden c then some (c, rule) else none
  | .app .. =>
    let f := e.getAppFn
    let rule := match f.constName? with
      | some c => if (`LHL).isPrefixOf c || (`LambdaHoare).isPrefixOf c then c else rule
      | none => rule
    firstM? (f :: e.getAppArgs.toList) (ruleAround forbidden rule)
  | .lam _ d b _ | .forallE _ d b _ => ruleAround forbidden rule d <|> ruleAround forbidden rule b
  | .letE _ t v b _ => ruleAround forbidden rule t <|> ruleAround forbidden rule v <|> ruleAround forbidden rule b
  | .mdata _ b | .proj _ _ b => ruleAround forbidden rule b
  | _ => none
where
  firstM? : List Expr → (Expr → Option (Name × Name)) → Option (Name × Name)
    | [], _ => none
    | x :: xs, f => (f x).orElse fun _ => firstM? xs f

-- @tg: implements:: [[openspec:lh-bench#Export stays inside the arm closure]]
/-- A forbidden constant the built proof reaches, through λHoare's own constants: the constant
    and the rule applied around it. -/
def forbiddenUse (env : Environment) (forbidden : Array Name) (proof : Expr) :
    Option (Name × Name) := Id.run do
  let isF (c : Name) := forbidden.any (·.isPrefixOf c)
  if let some r := ruleAround isF .anonymous proof then return some r
  let mut seen : NameSet := {}
  let mut todo := proof.getUsedConstants.toList
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    unless isOwn env c do continue
    let some ci := env.find? c | continue
    let some v := ci.value? (allowOpaque := true) | continue
    if let some (f, _) := ruleAround isF .anonymous v then return some (f, c)
    todo := v.getUsedConstants.toList ++ todo
  return none

/-- The definitions to inline: constants the script names whose module is outside `closure`,
    with the definitions they in turn need, dependencies first. -/
partial def toInline (env : Environment) (closure : NameSet) (names : List Name) :
    Except String (Array Name) := do
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for n in names do
    (out, seen) ← go n out seen
  return out
where
  go (n : Name) (out : Array Name) (seen : NameSet) : Except String (Array Name × NameSet) := do
    if seen.contains n then return (out, seen)
    let seen := seen.insert n
    if (`LambdaHoare.Region).isPrefixOf n then return (out, seen)
    let some m := homeOf env n | return (out, seen)
    if closure.contains m then return (out, seen)
    match env.find? n with
    | some (.defnInfo d) =>
      let mut out := out
      let mut seen := seen
      for c in d.value.getUsedConstants ++ d.type.getUsedConstants do
        (out, seen) ← go c out seen
      return (out.push n, seen)
    | some _ =>
      throw s!"{n} (module {m}) is outside the template's import closure and is not a definition: it cannot be inlined (docs/lh/export.md)"
    | none => throw s!"unknown constant {n}"

/-- Elaborate `text` as a file of its own: a fresh `lean` process (this one's executable, with
    this process's `LEAN_PATH`), as the grader's `lhl-elab` will.  Its output. -/
def elabFile (text : String) : IO (UInt32 × String) := do
  let dir : System.FilePath := ".lake" / "lh_export"
  IO.FS.createDirAll dir
  let file := dir / s!"Task{← IO.monoNanosNow}.lean"
  IO.FS.writeFile file text
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #[file.toString] }
  IO.FS.removeFile file
  return (out.exitCode, out.stdout ++ out.stderr)

structure Result where
  region : String
  theorem_ : String
  inlined : Array Name
  lines : Nat

/-- The `using` tactic sequence of a `lh_wp`/`lh_hoare`/`lh_vcgen` call, if any. -/
partial def findUsing (s : Syntax) : Option Syntax :=
  match s with
  | .node _ _ args => Id.run do
    for i in [0:args.size] do
      if args[i]!.isAtom && args[i]!.getAtomVal.trimAscii.toString == "using" && i + 1 < args.size then
        return some args[i+1]!
      if let some u := findUsing args[i]! then return some u
    return none
  | _ => none

/-- The region's definition of `lh_using`: the `using` tactic's source, reindented, in a macro
    without hygiene so that it sees the goal's hypothesis names. -/
def usingMacro (u : Syntax) : String :=
  let raw := u.reprint.getD (toString u)
  let trimR (l : String) : String := (String.ofList (l.toList.reverse.dropWhile Char.isWhitespace)).toList.reverse |> String.ofList
  let lines := (raw.splitOn "\n").map trimR |>.filter (!·.isEmpty)
  let lead (l : String) : Nat := (l.toList.takeWhile (· == ' ')).length
  let ind := lines.tail.foldl (init := 1000) fun m l => min m (lead l)
  let body := match lines with
    | [] => []
    | l :: ls => ("    " ++ String.ofList (l.toList.drop (lead l))) ::
        ls.map (fun l => "    " ++ String.ofList (l.toList.drop ind))
  "set_option hygiene false in\n/-- The `using` tactic of the λHoare proof. -/\nmacro \"lh_using\" : tactic => `(tactic| (\n" ++
    "\n".intercalate body ++ "))"

/-- Build, check and return the region for the proof just recorded. -/
def assemble (arm : String) (templatePath : String) (proof : Expr) (using? : Option Syntax := none) :
    TacticM Result := do
  let env ← getEnv
  let tmpl ← IO.FS.readFile templatePath
  let (pre, region0, post) ← match splitTemplate tmpl with
    | .ok r => pure r
    | .error e => throwError "lh_export: {templatePath}: {e}"
  let (thmName, stmt) ← match okStatement region0 with
    | .ok r => pure r
    | .error e => throwError "lh_export: {templatePath}: {e}"
  let a ← readArm arm
  -- tests only: a forbidden constant planted in the proof, to check the refusal
  let inject := lh.export.inject.get (← getOptions)
  let proof ← if inject.startsWith "forbidden:" then do
      let c := (inject.drop 10).toString.toName
      let some ci := env.find? c | throwError "lh_export: inject: unknown constant {c}"
      let k := mkConst c (ci.levelParams.map fun _ => Level.zero)
      pure (mkApp (mkLambda `_ .default ci.type proof) k)
    else pure proof
  -- forbidden constants in the proof as built
  if let some (c, rule) := forbiddenUse env a.forbidden proof then
    let node := if rule.isAnonymous then "the proof's root" else toString rule
    throwError "lh_export: the proof reaches {c}, forbidden in the {arm} arm (arms/{arm}.json), introduced under {node}; no region printed (docs/lh/export.md)"
  let imports := templateImports tmpl
  let closure := importClosure env imports.toList
  let script ← scriptGet
  if script.isEmpty then
    throwError "lh_export: the tactic recorded no script (lh_export runs lh_wp, lh_hoare and lh_vcgen)"
  let consts := (← constsGet).toList.mergeSort (fun a b => a.toString < b.toString)
  let inl ← match toInline env closure consts with
    | .ok r => pure r
    | .error e => throwError "lh_export: {e}"
  -- inlined definitions, renamed
  let mut renames : Array (String × String) := #[]
  let mut k := 0
  for n in inl do
    k := k + 1
    renames := renames.push (n.toString, s!"lhx_{k}")
  let renamesL := renames.qsort (fun a b => a.1.length > b.1.length)
  let rename (s : String) : String := Id.run do
    let mut s := s
    for (o, n) in renamesL do s := replaceIdent s o n
    return s.replace "LambdaHoare.Region." ""
  let mut defs : Array String := #[]
  for n in inl do
    let some (.defnInfo d) := env.find? n | continue
    let ty ← exprSrc (← whnfR d.type)
    let v ← exprSrc d.value
    let some (_, nn) := renames.find? (·.1 == n.toString) | continue
    defs := defs.push s!"/-- `{n}`, inlined by λHoare's export. -/\ndef {nn} : {rename ty} :=\n  {indentRest 2 (rename v)}"
  let script := script.map rename |>.map fun l =>
    if inject == "break-refine" && (l.trimAsciiStart.toString.startsWith "refine (") then
      l.replace "refine (" "refine (LHL.lh_no_such_rule "
    else l
  let preamble ← regionText "LambdaHoare/Region/Tactics.lean"
  let preamble ← if arm == "vcgen" then
      pure (preamble ++ "\n" ++ (← regionText "LambdaHoare/Region/Vcgen.lean"))
    else pure preamble
  let regionBody :=
    s!"-- Exported by λHoare (lh_export, {arm} arm); generated, do not edit.\n" ++ preamble ++ "\n" ++
    String.join (defs.toList.map (· ++ "\n\n")) ++
    (match using? with | some u => usingMacro u ++ "\n\n" | none => "") ++
    stmt ++ "\n" ++ "\n".intercalate (script.toList.map ("  " ++ ·)) ++ "\n"
  -- the round trip: the spliced template, in a fresh environment with the template's imports
  let spliced := pre ++ startMarker ++ "\n" ++ regionBody ++ endMarker ++ post
  let offset := (pre.splitOn "\n").length
  let full := (`LHL.Task).str thmName
  let (code, out) ← elabFile (spliced ++ s!"\n#print axioms {full}\n")
  let errs := (out.splitOn "\n").filter (·.contains ": error")
  unless code == 0 && errs.isEmpty do
    let first := errs.head?.getD (out.take 2000).toString
    -- `Task….lean:<line>:<col>: error: …`
    let ln := ((first.splitOn ":")[1]?.bind (·.toNat?)).getD 0
    let lines := spliced.splitOn "\n"
    let text := (lines[ln - 1]?.getD "").trimAscii.toString
    let stepLine := (lines.take ln).reverse.find? (fun l => l.trimAsciiStart.toString.startsWith "refine ")
    let rule := match stepLine with
      | some l =>
        let s := ((l.trimAsciiStart.toString.drop 7).toString.trimAsciiStart.toString.toList.dropWhile (· == '('))
        String.ofList (s.takeWhile (fun c => c != ' ' && c != ')'))
      | none => "?"
    let msg := (out.splitOn "\n").dropWhile (!·.contains ": error") |>.take 30
    throwError "lh_export: the region does not elaborate under {templatePath}'s header: no region\n  line {ln - offset} of the region: {(text.take 200).toString}\n  rule: {rule}\n  error:\n{"\n".intercalate msg}\n  doc: docs/lh/export.md"
  -- the axioms, as `#print axioms` reports them after the template
  let axText := " ".intercalate (((out.splitOn "\n").dropWhile (!·.contains "depends on axioms")).take 4)
  let inside := ((axText.splitOn "[")[1]?.bind fun s => (s.splitOn "]").head?).getD ""
  let axs := (inside.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  for x in axs do
    unless ["propext", "Classical.choice", "Quot.sound"].contains x do
      throwError "lh_export: {full} depends on the axiom {x}"
  return { region := regionBody, theorem_ := thmName, inlined := inl, lines := (regionBody.splitOn "\n").length }

/-- `lh_export (arm:=hoare)? template:="path" (out:="path")? tac`. -/
syntax (name := lhExport) "lh_export" (" arm:=" ident)? " template:=" str (" out:=" str)? ppSpace tactic : tactic

@[tactic lhExport] unsafe def evalLhExport : Tactic := fun stx => do
  let templatePath := stx[3].isStrLit?.getD ""
  let arm := if stx[1].getNumArgs > 0 then stx[1][1].getId.toString else
    -- `tasks/<family>/<arm>/<bench>.lean`
    match (templatePath.splitOn "/").reverse with
    | _ :: a :: _ => a
    | _ => ""
  let out? := if stx[4].getNumArgs > 0 then stx[4][1].isStrLit? else none
  let tac := stx[5]
  let g ← getMainGoal
  let id ← exportCounter.modifyGet fun n => (n + 1, n + 1)
  withOptions (fun o => (o.setBool `lh.export true).set `lh.export.id id) do
    evalTactic tac
  let proof ← instantiateMVars (mkMVar g)
  let r ← withOptions (fun o => o.set `lh.export.id id) do
    try assemble arm templatePath proof (findUsing tac)
    finally exportStore.modify (·.erase id)
  if let some out := out? then IO.FS.writeFile out r.region
  unless lh.export.quiet.get (← getOptions) do
    logInfo m!"lh_export: {r.theorem_}, {arm} arm, {r.lines} lines, {r.inlined.size} definitions inlined; the region elaborates under the template's header\n{r.region}"

end LambdaHoare.Export
