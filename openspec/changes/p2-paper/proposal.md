## Why

Paper P2 is planned after R4 ([[decisions#Two tracks and two papers]]). R1 to R4 and R1b to R1d are built, so its results exist and a draft can report them.

Track B. Milestone: none; it follows R4. **Trust base:** none is touched. The paper adds no Lean, ELPI or Rust code.

## What Changes

- `paper/p2/`: a LaTeX source built by `paper/p2/build.sh` into `build/p2.pdf`, with P1's layout.
- `paper/p2/scripts/results.py`: fills every measured number from `bench/results/*.json`, or counts it from the source it describes.

## Capabilities

### New Capabilities
- `paper-p2`: the reproducible build of paper P2, and the rules that tie its claims to evidence.

## Impact

- New folder `paper/p2/`; `paper/p2/build/` is ignored by git. No change to any other capability.
