#!/usr/bin/env python3
# @tg: implements:: [[openspec:rs-translator#One clause per Charon constructor]]
"""Audit R2's translator rust/elpi/lh_rs_translate.elpi against the pinned Charon AST, and the
generated Lean files under rust/out/ against the trusted-base rules.

  * every constructor of rust/elpi/charon-ctors.json (the enums the semantics reads, at the pin) has
    a clause header `% <Enum::Variant> — <file>:<line>` in the translator, translated or refused,
    and the cited line matches the pin;
  * every generated file under rust/out/ declares only `def`s, `namespace`/`open`/`end` and the
    linter option: no `axiom`, `theorem`, `sorry`, `admit` or `native_decide`.

It prints the problems and exits 1 on any.

  python3 -I scripts/check-rs-translator.py               check
  python3 -I scripts/check-rs-translator.py --elpi F      read the translator from F
  python3 -I scripts/check-rs-translator.py --self-test   remove the SwitchScrutinee::Discriminant
                                                          clauses and expect the check to fail

Standard library only (Python 3.11).
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ELPI = ROOT / "rust" / "elpi"
OUT = ROOT / "rust" / "out"
HEADER = re.compile(r"^% ([A-Z]\w*::\w+)(?: / [\w:]+)* — ([\w/.]+\.rs):(\d+)")
FORBIDDEN = re.compile(r"\b(axiom|theorem|lemma|sorry|admit|native_decide|instance|opaque|unsafe)\b")


def headers(text):
    out = {}
    for ln in text.split("\n"):
        if m := HEADER.match(ln):
            out.setdefault(m.group(1), f"{m.group(2)}:{m.group(3)}")
    return out


def check_translator(text):
    ctors = json.loads((ELPI / "charon-ctors.json").read_text())
    have = headers(text)
    problems = []
    for c, loc in sorted(ctors.items()):
        if c not in have:
            problems.append(f"{c} ({loc}): no clause header in the translator (translated or refused)")
        elif have[c] != loc:
            problems.append(f"{c}: header cites {have[c]}, the pin has {loc}")
    return problems


# @tg: implements:: [[openspec:rs-translator#Lean image output]]
def check_generated():
    problems = []
    for f in sorted(OUT.rglob("*.lean")):
        for i, ln in enumerate(f.read_text().split("\n"), 1):
            code = ln.split("--")[0]
            if FORBIDDEN.search(code):
                problems.append(f"{f.relative_to(ROOT)}:{i}: generated files declare only defs: {ln.strip()[:80]}")
    return problems


def without(text, ctor):
    """The translator without the clauses under `ctor`'s header (down to the next header)."""
    out, skip = [], False
    for ln in text.split("\n"):
        if m := HEADER.match(ln):
            skip = m.group(1) == ctor
        if not skip:
            out.append(ln)
    return "\n".join(out)


def main(argv):
    src = pathlib.Path(argv[argv.index("--elpi") + 1]) if "--elpi" in argv else ELPI / "lh_rs_translate.elpi"
    text = src.read_text()
    if "--self-test" in argv:
        # @tg: verifies:: [[openspec:rs-translator#One clause per Charon constructor#Coverage check names a missing constructor]]
        p = check_translator(without(text, "SwitchScrutinee::Discriminant"))
        assert any(x.startswith("SwitchScrutinee::Discriminant") for x in p), p
        print("self-test: removing SwitchScrutinee::Discriminant is reported:", p[0])
        return 0
    problems = check_translator(text) + check_generated()
    for p in problems:
        print(p)
    n = len(json.loads((ELPI / "charon-ctors.json").read_text()))
    print(f"{n} constructors, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
