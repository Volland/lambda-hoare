#!/bin/sh
# Build paper P1: build/p1.pdf. Usage: ./build.sh [--final]
#   --final  refuse to build while any result is pending.
# Needs XeLaTeX and BibTeX (TeX Live), and the fonts STIX Two Text/Math and JetBrains Mono
# (all SIL OFL); falls back to Latin Modern if they are missing.
set -eu
cd "$(dirname "$0")"
python3 -I scripts/results.py "$@"
mkdir -p build
run() { xelatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex >/dev/null \
          || { tail -40 build/main.log; exit 1; }; }
run
( cd build && BIBINPUTS=..: bibtex main >/dev/null ) || { cat build/main.blg; exit 1; }
run
run
mv build/main.pdf build/p1.pdf
if grep -q "There were undefined references\|Citation .* undefined" build/main.log; then
  echo "warning: undefined references or citations (see build/main.log)" >&2
  [ "${1:-}" = "--final" ] && exit 1
fi
echo "built paper/p1/build/p1.pdf"
