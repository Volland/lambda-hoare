#!/bin/sh
# Build LHL's grader image from runner/Containerfile at the pin, for LLM runs, which must be
# graded in LHL's sandbox (bwrap inside the image). Needs podman or docker. Not used by the
# no-LLM evaluation, which grades natively (bench/setup_grader.sh).
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
lhl="$here/.lake/packages/LHL"
engine=${CONTAINER_ENGINE:-$(command -v podman || command -v docker || true)}
[ -n "$engine" ] || { echo "container.sh: no podman or docker" >&2; exit 2; }
sha=$(cd "$lhl" && git rev-parse HEAD 2>/dev/null || echo 1cd8c69c00f9295cbe2bd82861cafbd2684ea480)
"$engine" build -f "$lhl/runner/Containerfile" -t "lhl-grader:$sha" "$lhl"
echo "image lhl-grader:$sha built; grade with: $engine run --rm -v \$PWD:/work lhl-grader:$sha python -m lhlrun grade …"
