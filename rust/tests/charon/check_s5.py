#!/usr/bin/env python3
"""Checks the committed S5 LLBC (rust/tests/charon/s5.llbc). Standard library only."""
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent


def local_funs(tr):
    for f in tr["fun_decls"]:
        if f and "Ok" in f and f["Ok"]["item_meta"].get("is_local"):
            yield f["Ok"]


def path_of(tr, fun):
    """The function's span line, mapped to its module by the source layout of s5/src/lib.rs."""
    return fun["item_meta"]["span"]["Untagged"]["data"]["beg"]["line"]


def main() -> int:
    tr = json.loads((HERE / "s5.llbc").read_text())["translated"]
    funs = list(local_funs(tr))
    by_src = {}
    for f in funs:
        first = (f["item_meta"].get("source_text") or "").split("(")[0]
        by_src.setdefault(first, []).append(f)

    # @tg: verifies:: [[openspec:lh-workspace#Charon extraction of safe functions#Three functions are extracted]]
    for name in ("pub fn sum", "pub fn area", "pub fn bump"):
        assert by_src.get(name), f"no LLBC function declaration for {name}"

    # @tg: verifies:: [[openspec:lh-workspace#Charon extraction of safe functions#Overflow checks are explicit]]
    bump = min(by_src["pub fn bump"], key=lambda f: f["def_id"])
    stmts = bump["body"]["Structured"]["body"]["statements"]
    asserts = [s["kind"]["Assert"] for s in stmts if isinstance(s["kind"], dict) and "Assert" in s["kind"]]
    assert asserts and "Overflow" in asserts[0]["assert"]["check_kind"], "bump: no Assert with check_kind Overflow"

    # @tg: verifies:: [[openspec:lh-workspace#Charon extraction of safe functions#Attribute survival is recorded]]
    attrs = {path_of(tr, f): f["item_meta"]["attr_info"]["attributes"] for f in funs}
    tool = [a for a in sum(attrs.values(), []) if "Unknown" in a and a["Unknown"]["path"].startswith("lh::")]
    docs = [a for a in sum(attrs.values(), []) if "DocComment" in a and a["DocComment"].startswith("lh::")]
    assert len(tool) == 4, f"expected lh:: tool attributes from routes 1 and 2, got {tool}"
    assert len(docs) == 2, f"expected two doc-carried contracts, got {docs}"
    # @tg: verifies:: [[openspec:lh-workspace#Charon extraction of safe functions#Dropped attributes select the syn fallback]]
    # The attributes were not dropped, so the decision must keep syn rejected; were `tool` empty,
    # this would require the syn route to be the chosen option instead.
    decisions = (HERE.parent.parent.parent / "tg.md" / "decisions.md").read_text()
    chosen_syn = '<option id="s5-syn" outcome="chosen">' in decisions
    assert chosen_syn == (not tool), "the syn fallback is chosen exactly when the attributes are dropped"
    print("s5.llbc: 3 functions, explicit overflow Assert, tool and doc routes reach LLBC")
    return 0


if __name__ == "__main__":
    sys.exit(main())
