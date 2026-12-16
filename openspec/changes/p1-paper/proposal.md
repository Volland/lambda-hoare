## Why

Paper P1 is planned ([[decisions#Two tracks and two papers]], [[decisions#P1 evaluates both without and with an LLM]]), but no change covers writing it. It can be drafted before the milestones that produce its numbers, provided that no number is ever typed by hand. This change scaffolds the paper so that every result comes from a file the benchmark writes, and a draft can never pass for a finished paper.

Track A. Milestone: none; it runs alongside M0–M5 and is finished after M5. **Trust base:** none is touched. The paper adds no Lean, ELPI or Rust code.

## What Changes

- `paper/p1/`: a LaTeX source (`main.tex`, `preamble.tex`, `sections/`, `figures/` in TikZ, `refs.bib`) built with XeLaTeX and BibTeX by `paper/p1/build.sh` into `paper/p1/build/p1.pdf`, A4, with vector figures, embedded fonts and CMYK colours.
- `paper/p1/scripts/results.py`: reads `bench/results/*.json` and writes `build/results.tex`, one `\defres` per result key. A key with no value prints as a visible pending marker.
- `build.sh --final`: refuses to build while any key is pending.
- The LLM section (RQ5) stays conditional on the licence decision that M5 gates.

## Capabilities

### New Capabilities
- `paper-p1`: the reproducible build of paper P1, and the rules that tie its claims to evidence.

## Impact

- New folder `paper/p1/`; `paper/p1/build/` is ignored by git.
- No change to any other capability.
