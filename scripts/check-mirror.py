#!/usr/bin/env python3
# @tg: implements:: [[openspec:lh-exec#Mirror coverage check]]
"""Audit the ELPI mirror against the pinned LHL sources.

Every BigStep constructor, every case of evalExpr/evalBExpr/evalArgs, every operator case of
IntBinOp.apply/IntUnOp.apply and every arm of LHL.Interp.run that yields `blocked` or `outOfFuel`
must have exactly one clause header `% <key> — <File>.lean:L<n>` in elpi/*.elpi, with the line
of its source. Every constructor of the syntax types must have exactly one `type` declaration in
elpi/lh_ast.elpi commented the same way. Missing, duplicated, extra and mislined entries are
listed, sorted, and the exit status is 1.

  python3 -I scripts/check-mirror.py            check
  python3 -I scripts/check-mirror.py --fix      also rewrite `L@<key>` placeholders and drifted lines
  python3 -I scripts/check-mirror.py --root R   read LHL from R instead of .lake/packages/LHL
  python3 -I scripts/check-mirror.py --elpi D   read the clauses from D instead of elpi/
  python3 -I scripts/check-mirror.py --proof    check the proof layer instead (M3): every
      constructor of LHL.WP.WpD (WP/WP.lean) and LHL.Hoare.HoareP (Hoare/Hoare.lean) has exactly
      one clause header `% WpD.<ctor> — WP/WP.lean:L<n>` / `% HoareP.<ctor> — Hoare/Hoare.lean:L<n>`
      (text may follow the line, e.g. the helper the clause emits)
  python3 -I scripts/check-mirror.py --vcgen    check the VCGen clauses instead (M4): every defining
      equation of LHL.Vcgen.vcj, LHL.Vcgen.rel and LHL.Vcgen.annotAux (Vcgen/Vcgen.lean) has exactly
      one clause header `% vcj.<case> — Vcgen/Vcgen.lean:L<n>` (`ite_none`/`ite_some` for vcj's two
      conditional equations)
  python3 -I scripts/check-mirror.py --opsem    check the opsem rule library instead (M4): every
      BigStep constructor (Core.lean) is inverted exactly once in LambdaHoare/Opsem/Rules.lean,
      under a header `-- BigStep.<ctor> — Core.lean:L<n>` (`--rules F` reads F instead)
  python3 -I scripts/check-mirror.py --conc     check only the interleaving mirror (M6): every
      constructor of LHL.Conc.CStep (concurrency/LHLConc/Semantics.lean) has exactly one clause
      header `% CStep.<ctor> — Semantics.lean:L<n>`; the default check includes it

Standard library only (Python 3.11).
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
AST_TYPES = ["IntBinOp", "IntUnOp", "IntCmpOp", "BvUnOp", "BvBinOp", "BvCmpOp", "Fault",
             "Expr", "BExpr", "Cmd", "Exit"]
HEADER = re.compile(r"^%\s*([A-Za-z][\w.]*)\s+—\s+([\w/]+\.lean):L(\d+|@[\w.]+)\s*$")
TYPE_DECL = re.compile(r"^type\s.*%\s*([A-Za-z][\w.]*)\s+—\s+([\w/]+\.lean):L(\d+|@[\w.]+)\s*$")


def block(lines, start_pat, stop=lambda l: l.startswith(("def ", "theorem ", "/-!", "inductive ", "structure ", "abbrev ", "end "))):
    start = next(i for i, l in enumerate(lines) if re.match(start_pat, l))
    end = next((i for i in range(start + 1, len(lines)) if stop(lines[i])), len(lines))
    return start, end


def sources(lhl: pathlib.Path):
    core = (lhl / "LHL" / "Core.lean").read_text().splitlines()
    sound = (lhl / "LHL" / "Interp" / "Sound.lean").read_text().splitlines()
    exp = {}  # key -> (file, line)
    # constructors of the syntax types (declarations in lh_ast.elpi)
    decls = {}
    for ty in AST_TYPES:
        s, e = block(core, rf"inductive {ty} where")
        for i in range(s + 1, e):
            m = re.match(r"\s*\|\s*(.*)", core[i])
            if m and not core[i].strip().startswith("--"):
                for part in m.group(1).split("|"):
                    name = part.strip().split()[0] if part.strip() else None
                    if name and re.match(r"^\w+$", name):
                        decls[f"{ty}.{name}"] = ("Core.lean", i + 1)
    # BigStep constructors
    s, e = block(core, r"inductive BigStep")
    for i in range(s + 1, e):
        m = re.match(r"  \| (\w+)", core[i])
        if m:
            exp[f"BigStep.{m.group(1)}"] = ("Core.lean", i + 1)
    # evaluation cases
    for fn in ("evalExpr", "evalBExpr"):
        s, e = block(core, rf"def {fn} ")
        for i in range(s + 1, e):
            m = re.match(r"  \| \.(\w+)", core[i])
            if m:
                exp[f"{fn}.{m.group(1)}"] = ("Core.lean", i + 1)
    s, e = block(core, r"def evalArgs ")
    for i in range(s + 1, e):
        if core[i].startswith("  | [], "):
            exp["evalArgs.nil"] = ("Core.lean", i + 1)
        elif core[i].startswith("  | e :: es, "):
            exp["evalArgs.cons"] = ("Core.lean", i + 1)
    for fn in ("IntBinOp.apply", "IntUnOp.apply"):
        s, e = block(core, rf"def {re.escape(fn)} ")
        for i in range(s + 1, e):
            m = re.match(r"  \| \.(\w+),", core[i])
            if m:
                exp[f"{fn}.{m.group(1)}"] = ("Core.lean", i + 1)
    # propagation arms of run: outOfFuel at 0, a false assume, and blocked/outOfFuel of sub-runs
    s, e = block(sound, r"def run ")
    arm = None
    for i in range(s + 1, e):
        line = sound[i]
        if re.match(r"\s*\| 0, ", line):
            exp["run.zero"] = ("Interp/Sound.lean", i + 1)
        m = re.match(r"    \| \.(\w+)", line)
        if m:
            arm = m.group(1)
        if arm and ".ok false => .blocked" in line:
            exp[f"run.{arm}.blocked"] = ("Interp/Sound.lean", i + 1)
        elif arm and re.match(r"\s*\| \.blocked => \.blocked", line):
            exp[f"run.{arm}.blocked"] = ("Interp/Sound.lean", i + 1)
        elif arm and re.match(r"\s*\| \.outOfFuel => \.outOfFuel", line):
            exp[f"run.{arm}.out_of_fuel"] = ("Interp/Sound.lean", i + 1)
    return decls, exp


def scan(pattern, files):
    found = {}
    for f in files:
        for n, line in enumerate(f.read_text().splitlines(), 1):
            m = pattern.match(line)
            if m:
                found.setdefault(m.group(1), []).append((f, n, m.group(2), m.group(3)))
    return found


def audit(expected, found, label):
    problems = []
    for key, (file, line) in sorted(expected.items()):
        hits = found.get(key, [])
        if not hits:
            problems.append(f"missing: {key} ({file}:L{line})")
        elif len(hits) > 1:
            problems.append(f"duplicate: {key} at " + ", ".join(f"{h[0].name}:{h[1]}" for h in hits))
        elif hits[0][2] != file or hits[0][3] != str(line):
            where = "" if hits[0][2] == file else f" ({hits[0][2]}, source in {file})"
            problems.append(f"mislined: {key} header L{hits[0][3]}, source L{line}{where}")
    for key in sorted(set(found) - set(expected)):
        family = key.rsplit(".", 1)[0]
        if family in {k.rsplit(".", 1)[0] for k in expected}:
            problems.append(f"extra: {key} at {found[key][0][0].name}:{found[key][0][1]}")
    return problems


def fix(expected, found):
    for key, hits in found.items():
        if key in expected and len(hits) == 1:
            f, n, _, _ = hits[0]
            file, line = expected[key]
            lines = f.read_text().splitlines(keepends=True)
            lines[n - 1] = re.sub(r"— [\w/]+\.lean:L(\d+|@[\w.]+)", f"— {file}:L{line}", lines[n - 1])
            f.write_text("".join(lines))


# @tg: implements:: [[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP]]
PROOF_HEADER = re.compile(r"^%\s*((?:WpD|HoareP)\.\w+)\s+—\s+([\w/]+\.lean):L(\d+)\b")
JUDGMENTS = [("WpD", "WP/WP.lean", "LHL.WP.WpD", "LHL/WP/WP.lean"),
             ("HoareP", "Hoare/Hoare.lean", "LHL.Hoare.HoareP", "LHL/Hoare/Hoare.lean")]


def proof_sources(lhl: pathlib.Path):
    exp = {}
    for short, rel, _, _ in JUDGMENTS:
        lines = (lhl / "LHL" / rel).read_text().splitlines()
        s, e = block(lines, rf"inductive {short} ")
        for i in range(s + 1, e):
            m = re.match(r"  \| (\w+)", lines[i])
            if m:
                exp[f"{short}.{m.group(1)}"] = (rel, i + 1)
    return exp


def proof_main(lhl, clauses) -> int:
    expected = proof_sources(lhl)
    found = {}
    for f in clauses:
        for n, line in enumerate(f.read_text().splitlines(), 1):
            m = PROOF_HEADER.match(line)
            # headers naming a helper's file (WPHelpers, HoareHelpers) document the helper, not a rule
            if m and m.group(2) in {rel for _, rel, _, _ in JUDGMENTS}:
                found.setdefault(m.group(1), []).append((f, n, m.group(2), m.group(3)))
    full = {short: (qual, path) for short, _, qual, path in JUDGMENTS}
    problems = []
    for key, (file, line) in sorted(expected.items()):
        short, ctor = key.split(".", 1)
        qual, path = full[short]
        hits = found.get(key, [])
        if not hits:
            problems.append(f"missing: {qual}.{ctor} ({path}:{line})")
        elif len(hits) > 1:
            problems.append(f"duplicate: {qual}.{ctor} at " + ", ".join(f"{h[0].name}:{h[1]}" for h in hits))
        elif hits[0][3] != str(line):
            problems.append(f"mislined: {qual}.{ctor} header L{hits[0][3]}, source {path}:{line}")
    for key in sorted(set(found) - set(expected)):
        problems.append(f"extra: {key} at {found[key][0][0].name}:{found[key][0][1]}")
    def count(short):
        keys = [k for k in expected if k.startswith(short + ".")]
        return f"{sum(1 for k in keys if len(found.get(k, [])) == 1)}/{len(keys)}"
    print(f"WpD {count('WpD')}, HoareP {count('HoareP')}")
    for p in sorted(problems):
        print(p)
    return 1 if problems else 0


# @tg: implements:: [[openspec:lh-vcgen#VC clauses mirror vcj]]
VC_HEADER = re.compile(r"^%\s*((?:vcj|rel|annotAux)\.\w+)\s+—\s+([\w/]+\.lean):L(\d+)\b")
VC_FUNS = [("vcj", r"def vcj "), ("rel", r"def rel "), ("annotAux", r"def annotAux ")]


def vcgen_sources(lhl: pathlib.Path):
    lines = (lhl / "LHL" / "Vcgen" / "Vcgen.lean").read_text().splitlines()
    exp = {}
    for fn, pat in VC_FUNS:
        s, e = block(lines, pat, stop=lambda l: l.startswith(("def ", "theorem ", "/-", "inductive ", "end ")))
        for i in range(s + 1, e):
            m = re.match(r"  \| (?:[\w_]+, )?\.(\w+)\b(.*)", lines[i])
            if not m:
                continue
            case = m.group(1)
            if fn == "vcj" and case == "ite":
                case = "ite_some" if "(some" in m.group(2) else "ite_none"
            exp[f"{fn}.{case}"] = ("Vcgen/Vcgen.lean", i + 1)
    return exp


def vcgen_main(lhl, clauses) -> int:
    expected = vcgen_sources(lhl)
    found = {}
    for f in clauses:
        for n, line in enumerate(f.read_text().splitlines(), 1):
            m = VC_HEADER.match(line)
            if m:
                found.setdefault(m.group(1), []).append((f, n, m.group(2), m.group(3)))
    problems = []
    for key, (file, line) in sorted(expected.items()):
        hits = found.get(key, [])
        if not hits:
            problems.append(f"missing: LHL.Vcgen.{key} (LHL/{file}:{line})")
        elif len(hits) > 1:
            problems.append(f"duplicate: LHL.Vcgen.{key} at " + ", ".join(f"{h[0].name}:{h[1]}" for h in hits))
        elif hits[0][2] != file or hits[0][3] != str(line):
            problems.append(f"mislined: LHL.Vcgen.{key} header L{hits[0][3]}, source LHL/{file}:{line}")
    for key in sorted(set(found) - set(expected)):
        problems.append(f"extra: {key} at {found[key][0][0].name}:{found[key][0][1]}")
    def count(fn):
        keys = [k for k in expected if k.startswith(fn + ".")]
        return f"{sum(1 for k in keys if len(found.get(k, [])) == 1)}/{len(keys)}"
    print(f"vcj {count('vcj')}, rel {count('rel')}, annotAux {count('annotAux')}")
    for p in sorted(problems):
        print(p)
    return 1 if problems else 0


# @tg: implements:: [[openspec:lh-opsem#Safe rules by BigStep inversion]]
OPSEM_HEADER = re.compile(r"^\s*--\s*(BigStep\.\w+)\s+—\s+([\w/]+\.lean):L(\d+)\b")


def opsem_main(lhl, rules: pathlib.Path) -> int:
    _, exp = sources(lhl)
    expected = {k: v for k, v in exp.items() if k.startswith("BigStep.")}
    found = scan(OPSEM_HEADER, [rules])
    problems = audit(expected, found, "inversion")
    ok = sum(1 for k in expected if len(found.get(k, [])) == 1)
    print(f"BigStep {ok}/{len(expected)} inverted")
    for p in sorted(problems):
        print(p)
    return 1 if problems else 0


def conc_sources(lhl: pathlib.Path):
    lines = (lhl / "concurrency" / "LHLConc" / "Semantics.lean").read_text().splitlines()
    s, e = block(lines, r"inductive CStep ")
    exp = {}
    for i in range(s + 1, e):
        m = re.match(r"  \| (\w+)", lines[i])
        if m:
            exp[f"CStep.{m.group(1)}"] = ("Semantics.lean", i + 1)
    return exp


def conc_problems(lhl, clauses):
    expected = conc_sources(lhl)
    found = {k: v for k, v in scan(HEADER, clauses).items() if k.startswith("CStep.")}
    problems = audit(expected, found, "clause")
    for key in sorted(set(found) - set(expected)):
        if f"extra: {key}" not in " ".join(problems):
            problems.append(f"extra: {key} at {found[key][0][0].name}:{found[key][0][1]}")
    ok = sum(1 for k in expected if len(found.get(k, [])) == 1)
    return f"CStep {ok}/{len(expected)}", problems


def conc_main(lhl, clauses) -> int:
    summary, problems = conc_problems(lhl, clauses)
    print(summary)
    for p in sorted(problems):
        print(p)
    return 1 if problems else 0


def main(argv) -> int:
    lhl = ROOT / ".lake" / "packages" / "LHL"
    if "--root" in argv:
        lhl = pathlib.Path(argv[argv.index("--root") + 1])
    elpi_dir = pathlib.Path(argv[argv.index("--elpi") + 1]) if "--elpi" in argv else ROOT / "elpi"
    elpi = sorted(elpi_dir.glob("*.elpi"))
    ast = [f for f in elpi if f.name == "lh_ast.elpi"]
    clauses = [f for f in elpi if f.name != "lh_ast.elpi"]
    if "--proof" in argv:
        return proof_main(lhl, clauses)
    if "--vcgen" in argv:
        return vcgen_main(lhl, clauses)
    if "--conc" in argv:
        return conc_main(lhl, clauses)
    if "--opsem" in argv:
        rules = pathlib.Path(argv[argv.index("--rules") + 1]) if "--rules" in argv else \
            ROOT / "LambdaHoare" / "Opsem" / "Rules.lean"
        return opsem_main(lhl, rules)
    decls, expected = sources(lhl)
    if "--fix" in argv:
        fix(decls, scan(TYPE_DECL, ast))
        fix(expected, scan(HEADER, clauses))
    found_decls = scan(TYPE_DECL, ast)
    found = scan(HEADER, clauses)
    problems = audit(decls, found_decls, "decl") + audit(expected, found, "clause")
    conc_summary, conc_probs = conc_problems(lhl, clauses)
    problems += conc_probs
    def count(prefix):
        keys = [k for k in expected if k.startswith(prefix)]
        ok = [k for k in keys if len(found.get(k, [])) == 1]
        return f"{len(ok)}/{len(keys)}"
    ok_decls = sum(1 for k in decls if len(found_decls.get(k, [])) == 1)
    ops = [k for k in expected if k.startswith(("IntBinOp.apply.", "IntUnOp.apply."))]
    ok_ops = sum(1 for k in ops if len(found.get(k, [])) == 1)
    print(f"BigStep {count('BigStep.')}, evalExpr {count('evalExpr.')}, evalBExpr {count('evalBExpr.')}, "
          f"evalArgs {count('evalArgs.')}, run propagation {count('run.')}, "
          f"operators {ok_ops}/{len(ops)}, syntax declarations {ok_decls}/{len(decls)}, {conc_summary}")
    for p in sorted(problems):
        print(p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
