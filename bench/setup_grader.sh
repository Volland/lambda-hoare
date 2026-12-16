#!/bin/sh
# Build LHL's grader natively, at the pin: lhl-elab, lhl-check (lake) and comparator
# (LHL's tools/build-comparator.sh), comparator moved to .lake/comparator.
# The no-LLM evaluation grades natively and unconfined (decision "Grading runs LHL's grader
# unchanged"); an LLM run must use bench/container.sh instead.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
lhl="$here/.lake/packages/LHL"
cd "$here"
lake build LHL/lhl-elab LHL/lhl-check
if [ ! -x "$here/.lake/comparator/.lake/build/bin/comparator" ]; then
  (cd "$lhl" && sh tools/build-comparator.sh)
  rm -rf "$here/.lake/comparator"
  mv "$lhl/.lake/comparator" "$here/.lake/comparator" 2>/dev/null || mv "$lhl/comparator" "$here/.lake/comparator"
fi
echo "grader ready: $lhl/.lake/build/bin/lhl-elab, lhl-check; comparator in .lake/comparator"
