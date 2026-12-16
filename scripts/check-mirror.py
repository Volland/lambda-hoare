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


def main(argv) -> int:
    lhl = ROOT / ".lake" / "packages" / "LHL"
    if "--root" in argv:
        lhl = pathlib.Path(argv[argv.index("--root") + 1])
    elpi_dir = pathlib.Path(argv[argv.index("--elpi") + 1]) if "--elpi" in argv else ROOT / "elpi"
    elpi = sorted(elpi_dir.glob("*.elpi"))
    ast = [f for f in elpi if f.name == "lh_ast.elpi"]
    clauses = [f for f in elpi if f.name != "lh_ast.elpi"]
    decls, expected = sources(lhl)
    if "--fix" in argv:
        fix(decls, scan(TYPE_DECL, ast))
        fix(expected, scan(HEADER, clauses))
    found_decls = scan(TYPE_DECL, ast)
    found = scan(HEADER, clauses)
    problems = audit(decls, found_decls, "decl") + audit(expected, found, "clause")
    def count(prefix):
        keys = [k for k in expected if k.startswith(prefix)]
        ok = [k for k in keys if len(found.get(k, [])) == 1]
        return f"{len(ok)}/{len(keys)}"
    ok_decls = sum(1 for k in decls if len(found_decls.get(k, [])) == 1)
    ops = [k for k in expected if k.startswith(("IntBinOp.apply.", "IntUnOp.apply."))]
    ok_ops = sum(1 for k in ops if len(found.get(k, [])) == 1)
    print(f"BigStep {count('BigStep.')}, evalExpr {count('evalExpr.')}, evalBExpr {count('evalBExpr.')}, "
          f"evalArgs {count('evalArgs.')}, run propagation {count('run.')}, "
          f"operators {ok_ops}/{len(ops)}, syntax declarations {ok_decls}/{len(decls)}")
    for p in sorted(problems):
        print(p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
