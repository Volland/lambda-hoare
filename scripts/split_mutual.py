#!/usr/bin/env python3
"""Split the `mutual … end` blocks of a lean-elpi export into their strongly connected components.

lean-elpi 0.4.6 emits every judgment family of a signature in one `mutual` block. Lean elaborates a
mutual block of hundreds of inductives very slowly, so this script regroups the block: each
strongly connected component of the "constructor mentions family" graph becomes its own `mutual`
block (or a plain `inductive` when it is a single family), in dependency order. Every constructor
line is kept byte for byte; only the grouping changes, so the regrouped file declares the same
inductive types.

Usage: split_mutual.py IN OUT
"""
# @tg: implements:: [[openspec:rs-semantics#LLBC LF signature]]
import re
import sys


def parse_block(lines):
    """The inductives of a mutual block: (name, [lines]) in source order."""
    items, cur = [], None
    for ln in lines:
        m = re.match(r"inductive (\S+) ", ln)
        if m:
            cur = (m.group(1), [ln])
            items.append(cur)
        elif cur is not None:
            cur[1].append(ln)
    return items


def sccs(names, edges):
    """Tarjan's algorithm; components come out in reverse topological order (dependencies first)."""
    index, low, on, stack, out, counter = {}, {}, set(), [], [], [0]

    def visit(v):
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for w in edges[v]:
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            out.append(comp)

    sys.setrecursionlimit(10000)
    for v in names:
        if v not in index:
            visit(v)
    return out


def regroup(lines, prefix):
    items = parse_block(lines)
    names = [n for n, _ in items]
    short = {n: n.split(".")[-1] for n in names}
    body = {n: "\n".join(b) for n, b in items}
    edges = {}
    for n in names:
        refs = set(re.findall(re.escape(prefix) + r"([A-Z][A-Za-z0-9_]*)\b", body[n]))
        edges[n] = [m for m in names if short[m] in refs and m != n]
    order = {n: i for i, n in enumerate(names)}
    out = []
    for comp in sccs(names, edges):
        comp.sort(key=order.get)
        if len(comp) == 1:
            out.extend(items[order[comp[0]]][1])
        else:
            out.append("mutual")
            for n in comp:
                out.extend(items[order[n]][1])
            out.append("end")
    return out


def split_lines(lines):
    """The export's lines with every mutual block regrouped."""
    m = re.match(r"namespace (\S+)", lines[0])
    prefix = (m.group(1) + ".") if m else ""
    out, i = [], 0
    while i < len(lines):
        if lines[i] == "mutual":
            j = lines.index("end", i + 1)
            out.extend(regroup(lines[i + 1 : j], prefix))
            i = j + 1
        else:
            out.append(lines[i])
            i += 1
    return out


def main():
    src, dst = sys.argv[1], sys.argv[2]
    lines = open(src).read().split("\n")
    open(dst, "w").write("\n".join(split_lines(lines)))


if __name__ == "__main__":
    main()
