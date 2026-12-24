# Paper P1 — Hoare Logic as Clauses

LaTeX source of paper P1 (λProlog proof search over Meta's Leanified Hoare Logic).
Spec: `openspec/changes/p1-paper/`.

## Build

    ./build.sh           # draft: missing results print as ◆key markers
    ./build.sh --final   # refuses to build while any result is pending

Output: `build/p1.pdf` (A4, vector figures, embedded fonts, CMYK colours).
Needs XeLaTeX and BibTeX (TeX Live), the fonts STIXGeneral, STIX Two Math and JetBrains Mono
(both under the OFL; Latin Modern is used if they are missing).

## Results

No number is typed by hand. `scripts/results.py` reads `bench/results/*.json` and writes
`build/results.tex` (`bench/p1_measure.py` writes the paper's own `P1.json`); the text uses `\res{key}`. The key map is at the top of the script.

## Layout

- `main.tex`, `preamble.tex`: document and style
- `sections/`: one file per section
- `figures/`: TikZ figures, one per file
- `refs.bib`: bibliography (natbib, abbrvnat)
