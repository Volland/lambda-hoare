#!/usr/bin/env python3
"""List the LHL constants λHoare's mirror and Lean files name, and fail if one is missing at the pin.

Names come from the clause headers and declaration comments in elpi/*.elpi (`% BigStep.skip —
Core.lean:L431` names `LHL.BigStep.skip`; `% evalExpr.lit — …` names `LHL.evalExpr`; `% run.… —
Interp/Sound.lean:…` names `LHL.Interp.run`), from string literals `"LHL.…"` in elpi/*.elpi, and
from `LHL.…` identifiers in LambdaHoare/, tests/ and certs/ (proof-layer headers `% WpD.… — WP/…`
and `% HoareP.… — Hoare/…` name `LHL.WP.WpD.…` and `LHL.Hoare.HoareP.…`; VCGen headers
`% vcj.… — Vcgen/…` name `LHL.Vcgen.vcj`, and M4's own list adds the markers and statements). Each is resolved in the pinned LHL by Lean
itself (`lake env lean --stdin`): the longest prefix that is a constant counts, so `LHL.X.procs`
resolves through the constant `LHL.X`; namespaces and module names count too. Upstream renames
fail CI here.

  python3 -I scripts/list-lhl-names.py [--list]
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
HEADER = re.compile(r"%\s*([A-Za-z][\w.]*)\s+—\s+([\w/]+\.lean):L\d+")
IDENT = re.compile(r"\bLHL(?:\.[A-Za-z_]\w*)+")
CASE_FNS = ("evalExpr", "evalBExpr", "evalArgs", "IntBinOp.apply", "IntUnOp.apply")
# The constants M4's layers are built against, named even where no file spells them out.
M4_NAMES = ["LHL.Vcgen.vcj", "LHL.Vcgen.rel", "LHL.Vcgen.annotAux", "LHL.Vcgen.At", "LHL.Vcgen.Lbl",
            "LHL.Vcgen.Rest", "LHL.Vcgen.Hyp", "LHL.Vcgen.Join", "LHL.Vcgen.InProc", "LHL.Vcgen.ProcVC",
            "LHL.Vcgen.MainVC", "LHL.Vcgen.ProgramProvable.intro", "LHL.Safe", "LHL.ProcHolds",
            "LHL.Holds", "LHL.BigStep"]


def header_name(key: str, file: str) -> str:
    # proof-layer headers (M3): `% WpD.seq — WP/WP.lean:L127` names `LHL.WP.WpD.seq`,
    # `% HoareP.seq — Hoare/Hoare.lean:L124` names `LHL.Hoare.HoareP.seq`
    if file.startswith("WP/"):
        return "LHL.WP." + key
    if file.startswith("Hoare/"):
        return "LHL.Hoare." + key
    # VCGen headers (M4): `% vcj.whileDo — Vcgen/Vcgen.lean:L568` names `LHL.Vcgen.vcj`
    if file.startswith("Vcgen/"):
        return "LHL.Vcgen." + key.split(".")[0]
    # interleaving headers (M6): `% CStep.seq — Semantics.lean:L264` names `LHL.Conc.CStep.seq`
    # (LHLConc's Syntax.lean and Semantics.lean open `namespace LHL.Conc`)
    # rely-guarantee headers (M6b): `% Triple.seq — Rules.lean:L118` names `LHL.Conc.RG.Triple.seq`
    # (LHLConc's RG/Rules.lean, RG/Par.lean and RG/Call.lean open `namespace LHL.Conc.RG`)
    if file in ("Rules.lean", "Par.lean", "Call.lean"):
        return "LHL.Conc.RG." + key
    if file in ("Semantics.lean", "Syntax.lean"):
        return "LHL.Conc." + key
    if file.startswith("Interp/"):
        return "LHL.Interp." + key.split(".")[0]
    for fn in CASE_FNS:
        if key.startswith(fn + "."):
            return "LHL." + fn
    return "LHL." + key


def collect():
    names = set(M4_NAMES)
    for f in sorted((ROOT / "elpi").glob("*.elpi")):
        text = f.read_text()
        for m in HEADER.finditer(text):
            names.add(header_name(m.group(1), m.group(2)))
        for m in re.finditer(r'"(LHL(?:\.[\w\']+)+)"', text):
            names.add(m.group(1))
        names.update(IDENT.findall(text))
    for d in ("LambdaHoare", "tests", "certs"):
        for f in sorted((ROOT / d).rglob("*.lean")):
            names.update(IDENT.findall(f.read_text()))
    # `LHL.Task` is the namespace of LHL's task templates (tasks/, not the LHL library); the
    # spliced template copy in tests/RefuteScope/ declares its own theorem there.
    # `LHL.lh_no_such_rule` is the deliberately unresolvable name `lh_export`'s test-only fault
    # injection (`lh.export.inject "break-refine"`, LambdaHoare/Export.lean) writes into a region.
    names.discard("LHL.lh_no_such_rule")
    return sorted(n for n in names if not (n == "LHL.Task" or n.startswith("LHL.Task.")))


def main(argv) -> int:
    names = collect()
    if "--list" in argv:
        print("\n".join(names))
    lst = ", ".join(f"`{n}" for n in names)
    # LHLConc (LHL's concurrency/ library, through LHLConc.Refute and LHLConc.RG) declares its constants under `LHL` too (`LHL.Conc.*`,
    # `LHL.CCmd.*`), named by the M6 interleaving clauses.
    src = f'''import LHL
import LHLConc.Refute
import LHLConc.RG
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut missing : Array Name := #[]
  for n in ([{lst}] : List Name) do
    let mut m := n
    let mut found := false
    while !m.isAnonymous && m != `LHL do
      -- a constant, a namespace (`open LHL.Interp`) or a module (`import LHL.Notation`)
      if env.contains m || env.isNamespace m || (env.getModuleIdx? m).isSome then found := true; break
      m := m.getPrefix
    unless found do missing := missing.push n
  for n in missing do IO.println s!"missing: {{n}}"
  IO.println s!"LHL names: {{{len(names)} - missing.size}}/{len(names)}"
'''
    r = subprocess.run(["lake", "env", "lean", "--stdin"], input=src, capture_output=True, text=True, cwd=ROOT)
    print(r.stdout.strip())
    if r.returncode != 0 or r.stderr.strip():
        print(r.stderr.strip())
        return 1
    return 0 if r.stdout.strip().endswith(f"{len(names)}/{len(names)}") else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
