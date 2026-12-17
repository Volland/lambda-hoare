import LambdaHoare.Conc.RG
import LambdaHoare.Export

/-!
# `lh_rg_export`: rely-guarantee proofs as LHL conc-rg task regions

`lh_rg_export template:="…/tasks/blogpost/conc-rg/<bench>.lean" lib:="certs/conc/<bench>.lean"
(out:="…")? (cert := c)` proves the goal with `lh_rg (cert := c)`, then assembles the task region:

1. the region preamble, copied from `LambdaHoare/Region/ConcRG.lean` between its `@region`
   markers (the closer and the derived rules `lh_rg` uses);
2. the certificate's lemma library, copied from `lib` between its `@region` markers;
3. the template's `_ok` statement and the script `lh_rg` ran, the certificate's annotations
   written out as terms (`exprSrc`), the failure stops (`lh_rg_stuck`) left out.

Before printing it refuses a proof that reaches one of the arm's forbidden constants; it then
splices the region into the template and elaborates the result in a fresh `lean` process under
the template's header, checking `#print axioms`. `lhl-check` is the only judge.
-/

namespace LambdaHoare.Conc

open Lean Meta Elab Tactic LambdaHoare.Proof LambdaHoare.Export LambdaHoare.ArmCheck

/-- The script with every `(rg_ann% c f k σ₀)` replaced by the annotation's source. -/
def expandAnns (c : Name) (src : String) : MetaM String := do
  let parts := src.splitOn "(rg_ann% "
  let mut out := parts.head!
  for p in parts.tail do
    -- `<cert> <field> <k> σ₀)<rest>`
    let some close := (p.splitOn "σ₀)").head? | throwError "lh_rg_export: bad annotation {p.take 80}"
    let ws := (close.splitOn " ").filter (!·.isEmpty)
    let field := ws[1]!
    let k := ws[2]!.toNat!
    let rest := (p.drop (close.length + "σ₀)".length)).toString
    let s ← withLocalDeclD `σ₀ (mkConst ``LHL.State) fun σ₀ => do
      exprSrc (← Cert.annValue c field k σ₀)
    out := out ++ "(" ++ s ++ ")" ++ rest
  return out

/-- `lh_rg_export template:="path" lib:="path" (out:="path")? (cert := c)`. -/
syntax (name := lhRgExport) "lh_rg_export" " template:=" str " lib:=" str (" out:=" str)?
  "(" &"cert" " := " ident ")" : tactic

-- @tg: implements:: [[openspec:lh-conc#Concurrent benchmark proofs]]
@[tactic lhRgExport] unsafe def evalLhRgExport : Tactic := fun stx => do
  let templatePath := stx[2].isStrLit?.getD ""
  let libPath := stx[4].isStrLit?.getD ""
  let out? := if stx[5].getNumArgs > 0 then stx[5][1].isStrLit? else none
  let c ← realizeGlobalConstNoOverloadWithInfo stx[9]
  let arm := "conc-rg"
  let g ← getMainGoal
  let (flds, src) ← rgScript c
  refineFields flds
  runScript src
  let proof ← instantiateMVars (mkMVar g)
  let env ← getEnv
  let a ← readArm arm
  if let some (k, rule) := forbiddenUse env a.forbidden proof then
    let node := if rule.isAnonymous then "the proof's root" else toString rule
    throwError "lh_rg_export: the proof reaches {k}, forbidden in the {arm} arm (arms/{arm}.json), introduced under {node}; no region printed (docs/lh/conc-rg.md)"
  let tmpl ← IO.FS.readFile templatePath
  let (pre, region0, post) ← match splitTemplate tmpl with
    | .ok r => pure r
    | .error e => throwError "lh_rg_export: {templatePath}: {e}"
  let (thmName, stmt) ← match okStatement region0 with
    | .ok r => pure r
    | .error e => throwError "lh_rg_export: {templatePath}: {e}"
  -- the script as run, annotations written out
  let mut fieldsSrc : Array String := #[]
  for i in [0:5] do
    fieldsSrc := fieldsSrc.push (← exprSrc flds[i]!)
  let body ← expandAnns c src
  let lines := (body.splitOn "\n").drop 1 |>.filter (!·.contains "lh_rg_stuck")
  let lines := lines.map fun l => l.replace "LambdaHoare.Region." ""
  let head := s!"  refine ⟨{fieldsSrc[0]!}, {fieldsSrc[1]!}, {fieldsSrc[2]!}, {fieldsSrc[3]!}, {fieldsSrc[4]!}, ?valid, ?init, ?main⟩"
  let preamble ← regionText "LambdaHoare/Region/ConcRG.lean"
  let lib ← regionText libPath
  let regionBody :=
    s!"-- Exported by λHoare (lh_rg_export, {arm} arm, certificate {c}); generated, do not edit.\n" ++
    preamble ++ "\n" ++ lib ++ "\n" ++
    "open LHL LHL.Conc LHL.Conc.RG in\n" ++ stmt ++ "\n" ++ head ++ "\n" ++ "\n".intercalate lines ++ "\n"
  let spliced := pre ++ startMarker ++ "\n" ++ regionBody ++ endMarker ++ post
  let full := (`LHL.Task).str thmName
  let (code, outp) ← elabFile (spliced ++ s!"\n#print axioms {full}\n")
  let errs := (outp.splitOn "\n").filter (·.contains ": error")
  unless code == 0 && errs.isEmpty do
    let msg := (outp.splitOn "\n").dropWhile (!·.contains ": error") |>.take 30
    throwError "lh_rg_export: the region does not elaborate under {templatePath}'s header: no region\n{"\n".intercalate msg}\n  doc: docs/lh/conc-rg.md"
  let axText := " ".intercalate (((outp.splitOn "\n").dropWhile (!·.contains "depends on axioms")).take 4)
  let inside := ((axText.splitOn "[")[1]?.bind fun s => (s.splitOn "]").head?).getD ""
  for x in (inside.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty) do
    unless ["propext", "Classical.choice", "Quot.sound"].contains x do
      throwError "lh_rg_export: {full} depends on the axiom {x}"
  if let some o := out? then IO.FS.writeFile o regionBody
  unless lh.export.quiet.get (← getOptions) do
    logInfo m!"lh_rg_export: {thmName}, {arm} arm, {(regionBody.splitOn "\n").length} lines; the region elaborates under the template's header"

end LambdaHoare.Conc
