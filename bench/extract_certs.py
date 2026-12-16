#!/usr/bin/env python3
"""Certificates for the positive Textbook benches, from Meta's VCGen reference proofs.

Usage: python3 -I bench/extract_certs.py [--check]

For each `ok` bench of `refs/textbook/expected.json` with a reference in `refs/textbook/vcgen/`,
reads `theorem <bench>_vc : MainVC program A spec invs cuts?` and writes
`certs/textbook/<bench>.lean`: the reference's definitions (the invariants and the helper
definitions they use, copied verbatim; no theorem), and

    def cert : LHL.Vcgen.Annots := [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := invs })]

in namespace `LambdaHoare.Certs.Textbook.<bench>`.  Cuts are dropped, since λHoare certificates
hold no cut (decision "Certificates hold no cuts"), and counted in `certs/textbook/INDEX.json`
(`cuts_dropped`), which `bench/run_lhl_tasks.py nollm` copies into `M5-nollm.json`.  The benches
whose reference is in `refs/textbook/wp/` have hand-written certificates in the same folder
(`"source": "hand"` in the index), or a recorded reason for having none (`"source": "none"`);
this script never overwrites them.

`--check` fails when a written file differs from what the script would write.
Standard library only.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL = ROOT / ".lake" / "packages" / "LHL"
REFS = LHL / "refs" / "textbook"
OUT = ROOT / "certs" / "textbook"

MAINVC = re.compile(r"theorem\s+(\w+)_vc\s*:\s*MainVC\s+program\s+(\[[^\]]*\])\s+spec\s+(\[[^\]]*\])(\s*\[[^\]]*\])?",
                    re.S)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|noncomputable\s+|protected\s+)*(def|abbrev|theorem|lemma|instance|structure|inductive|open|set_option|example|namespace|end|section|variable|attribute|macro|syntax|local|scoped)\b")


def manifest() -> dict:
    out = {}
    for line in (LHL / "tasks" / "manifest.jsonl").read_text().splitlines():
        t = json.loads(line)
        if t["family"] == "textbook":
            out[t["bench"]] = t
    return out


def blocks(text: str) -> list[tuple[str, str]]:
    """Top-level blocks: (keyword, text), a doc comment attached to the declaration after it."""
    out: list[tuple[str, str]] = []
    cur: list[str] = []
    kind = ""
    pending_doc: list[str] = []
    in_doc = False
    for line in text.splitlines():
        if in_doc:
            pending_doc.append(line)
            if "-/" in line:
                in_doc = False
            continue
        if line.startswith("/--") or line.startswith("/-!"):
            if cur:
                out.append((kind, "\n".join(cur).rstrip()))
                cur, kind = [], ""
            pending_doc = [line]
            in_doc = "-/" not in line
            continue
        m = DECL.match(line)
        if m:
            if cur:
                out.append((kind, "\n".join(cur).rstrip()))
            kind = m.group(1)
            cur = pending_doc + [line]
            pending_doc = []
        elif line.strip() == "" and not cur:
            continue
        else:
            cur.append(line)
    if cur:
        out.append((kind, "\n".join(cur).rstrip()))
    return out


def names(lst: str) -> list[str]:
    inner = lst.strip()[1:-1].strip()
    return [x.strip() for x in inner.split(",") if x.strip()] if inner else []


def module_name(bench: str) -> str:
    return f"textbook.{bench}"


def cert_file(bench: str, program_module: str, kept: list[str], invs: list[str], cuts: int, source: str) -> str:
    body = "\n\n".join(kept)
    inv_list = ", ".join(invs)
    note = f" Its {cuts} cut{'s' if cuts != 1 else ''} are dropped: λHoare certificates hold no cut." if cuts else ""
    return f"""import LHL.Vcgen.VcgenHelpers
import {program_module}

/-! The certificate of `{bench}` (Textbook), extracted by `bench/extract_certs.py` from {source}:
its definitions, copied verbatim, and its loop invariants.{note} -/

namespace LambdaHoare.Certs.Textbook.{bench}

open LHL LHL.Bench.Textbook

{body}

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, {{ spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [{inv_list}] }})]

end LambdaHoare.Certs.Textbook.{bench}
"""


def extract(bench: str, tasks: dict) -> tuple[str, dict]:
    path = REFS / "vcgen" / f"{bench}.lean"
    text = path.read_text()
    m = MAINVC.search(text)
    if not m or m.group(1) != bench:
        raise SystemExit(f"{path}: no `theorem {bench}_vc : MainVC program A spec invs`")
    if names(m.group(2)):
        raise SystemExit(f"{path}: A is not [] ({m.group(2)}): procedure contracts are not extracted")
    invs = names(m.group(3))
    cuts = len(names(m.group(4))) if m.group(4) else 0
    kept: list[str] = []
    for kind, block in blocks(text):
        if kind in ("def", "abbrev", "structure", "inductive"):
            kept.append(block)
        elif kind == "open":
            continue  # the certificate opens LHL and LHL.Bench.Textbook itself
    # the reference opens its program's namespace (`open LHL.Vcgen LHL.Bench.Textbook.ArraySum`)
    opens = re.findall(r"^open (.*)$", text, re.M)
    if opens:
        kept.insert(0, "\n".join(f"open {o}" for o in opens))
    prog = tasks[bench]["program_module"] if bench in tasks else None
    if prog is None:
        prog = next(t["program_module"] for t in manifest_all() if t["bench"] == bench)
    src = cert_file(bench, prog, kept, invs, cuts, f"`refs/textbook/vcgen/{bench}.lean`")
    defs_chars = sum(len(b) for b in kept if not b.startswith("open "))
    return src, {"source": "vcgen", "invariants": len(invs), "cuts_dropped": cuts, "chars": defs_chars,
                 "reference_chars": len(text)}


def manifest_all() -> list[dict]:
    return [json.loads(line) for line in (LHL / "tasks" / "manifest.jsonl").read_text().splitlines()]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    expected = json.loads((REFS / "expected.json").read_text())
    tasks = {t["bench"]: t for t in manifest_all() if t["family"] == "textbook"}
    OUT.mkdir(parents=True, exist_ok=True)
    index_path = OUT / "INDEX.json"
    index = json.loads(index_path.read_text()) if index_path.exists() else {}
    bad = []
    for bench in sorted(b for b, v in expected.items() if v == "ok"):
        if not (REFS / "vcgen" / f"{bench}.lean").exists():
            if index.get(bench, {}).get("source") not in ("hand", "none"):
                bad.append(f"{bench}: no VCGen reference, no hand-written certificate and no recorded reason")
            continue
        src, info = extract(bench, tasks)
        target = OUT / f"{bench}.lean"
        if args.check:
            if not target.exists() or target.read_text() != src:
                bad.append(f"{bench}: {target} differs from the extraction")
        else:
            target.write_text(src)
            index[bench] = info
    if not args.check:
        index_path.write_text(json.dumps(index, indent=2, sort_keys=True) + "\n")
    for b in bad:
        print(b)
    print(f"{sum(1 for v in index.values() if v['source'] == 'vcgen')} extracted, "
          f"{sum(1 for v in index.values() if v['source'] == 'hand')} hand-written, "
          f"{sum(1 for v in index.values() if v['source'] == 'none')} without a certificate, "
          f"{sum(v.get('cuts_dropped', 0) for v in index.values())} cuts dropped")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
