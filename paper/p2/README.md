# Paper P2 — Safe Rust as an LF Signature

LaTeX source of paper P2 (Track B). Spec: `openspec/changes/p2-paper/`.

    ./build.sh           # writes build/p2.pdf; fails on an undefined reference
    ./build.sh --final   # also refuses while a result is pending

`scripts/results.py` fills every measured number from `bench/results/*.json`, or counts it from the
source it describes. The text uses `\res{key}`. The tools and layout are those of `paper/p1`.
The text font is STIXGeneral, because XeTeX cannot pick bold or italic from the variable STIX Two Text of macOS.
