#!/usr/bin/env python3
# @tg: implements:: [[openspec:rs-semantics#LLBC LF signature]]
"""Audit the LLBC signature rust/elpi/lh_rs_sig.elpi against the pinned Charon AST (a6031c2).

rust/elpi/charon-ctors.json lists every constructor of the Charon enums the semantics reads, with
its file and line in the pin. rust/elpi/mirror.json gives each one either the clauses that give it
meaning (`rules`) or why it is outside R1 (`out`); R2's translator rejects the latter. The check:

  * every constructor of the snapshot is in mirror.json, and nothing else is;
  * every rule mirror.json names is a clause of the signature (a constructor is uncovered otherwise);
  * every clause header `% r1, r2 — Enum::Variant (file:line)` names clauses that exist, and a
    line it cites for a constructor matches the pin.

It prints, sorted, each covered constructor with its clauses, then the problems, and exits 1 on any.

  python3 -I scripts/check-rs-mirror.py                 check
  python3 -I scripts/check-rs-mirror.py --sig F         read the signature from F
  python3 -I scripts/check-rs-mirror.py --refresh DIR   rewrite charon-ctors.json from a Charon
                                                        checkout at a6031c2 (DIR/charon/src/ast)

Standard library only (Python 3.11).
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ELPI = ROOT / "rust" / "elpi"
ENUMS = {"bodies/structured.rs": ["StatementKind"],
         "bodies/expressions.rs": ["Operand", "Rvalue", "BinOp", "UnOp", "OverflowMode", "BorrowKind",
                                   "AggregateKind", "CastKind"],
         "bodies/places.rs": ["PlaceKind", "ProjectionElem"],
         "bodies.rs": ["BuiltinAssertKind", "SwitchScrutinee", "FnOperand"]}


def refresh(charon):
    ast = pathlib.Path(charon) / "charon" / "src" / "ast"
    out = {}
    for f, enums in ENUMS.items():
        lines = (ast / f).read_text().split("\n")
        for en in enums:
            start = next(i for i, ln in enumerate(lines) if re.match(rf"\s*pub enum {en}\b", ln))
            depth = 0
            for j in range(start, len(lines)):
                if depth == 1 and (m := re.match(r"\s{4}([A-Z]\w*)\b", lines[j])):
                    out[f"{en}::{m.group(1)}"] = f"{f}:{j + 1}"
                depth += lines[j].count("{") - lines[j].count("}")
                if depth == 0 and j > start:
                    break
    (ELPI / "charon-ctors.json").write_text(json.dumps(dict(sorted(out.items())), indent=1) + "\n")
    print(f"wrote rust/elpi/charon-ctors.json ({len(out)} constructors)")


def clauses(src):
    """Names of the signature's clauses: constants whose type is a judgment atom (not `type`, not
    a syntax constructor). A constant is a clause when its declaration's head is an applied family
    that is declared with a kind ending in `type`."""
    code = [ln.split("%")[0] for ln in src.split("\n")]
    decls = {}
    for ln in code:
        if m := re.match(r"^([a-z]\w*) : (.*)\.\s*$", ln):
            decls[m.group(1)] = m.group(2)
    judg = {n for n, t in decls.items() if t.strip().endswith("type") and "->" in t}
    out = set()
    for n, t in decls.items():
        head = t.split(" <- ")[0].strip().split(" ")[0]
        if head in judg:
            out.add(n)
    return out


def main(argv):
    if "--refresh" in argv:
        refresh(argv[argv.index("--refresh") + 1])
        return 0
    sig = pathlib.Path(argv[argv.index("--sig") + 1]) if "--sig" in argv else ELPI / "lh_rs_sig.elpi"
    src = sig.read_text()
    have = clauses(src)
    declared = set(re.findall(r"^([a-z]\w*) :", src, re.M))
    ctors = json.loads((ELPI / "charon-ctors.json").read_text())
    mirror = json.loads((ELPI / "mirror.json").read_text())
    problems = []
    for c in sorted(set(ctors) - set(mirror)):
        problems.append(f"{c} ({ctors[c]}): in the Charon pin but not in mirror.json")
    for c in sorted(set(mirror) - set(ctors)):
        problems.append(f"{c}: in mirror.json but not a constructor of the pin")
    covered = []
    for c in sorted(set(mirror) & set(ctors)):
        e = mirror[c]
        if "out" in e:
            continue
        missing = [r for r in e["rules"] if r not in have]
        if missing or not e["rules"]:
            problems.append(f"{c} ({ctors[c]}): uncovered, no clause {', '.join(missing) or '(none listed)'}")
        else:
            covered.append(f"{c} ({ctors[c]}): {', '.join(e['rules'])}")
    for i, ln in enumerate(src.split("\n"), 1):
        if not (m := re.match(r"^% ([a-z][\w, ]*?) — (.*)$", ln)):
            continue
        names = [n.strip() for n in m.group(1).split(",")]
        if any(" " in n for n in names) or "helper" in m.group(2):
            continue
        for n in names:
            if n not in declared:
                problems.append(f"lh_rs_sig.elpi:{i}: header names {n}, which the signature does not declare")
        for cm in re.finditer(r"(\w+::\w+) \(([\w/.]+):(\d+)\)", m.group(2)):
            c, f, line = cm.group(1), cm.group(2), cm.group(3)
            if c in ctors and ctors[c] != f"{f}:{line}":
                problems.append(f"lh_rs_sig.elpi:{i}: cites {c} at {f}:{line}, the pin has {ctors[c]}")
    for ln in covered:
        print(ln)
    out = sum(1 for c in mirror if "out" in mirror[c])
    print(f"-- {len(covered)} covered, {out} outside R1, {len(problems)} problems")
    for p in sorted(problems):
        print(f"ERROR {p}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
