#!/bin/sh
# Every experiment on the full corpus, including rebuilding the Lean proofs
# from scratch.  Expected time on a 16-core x86 machine: see the README.
set -eu
d=$(dirname "$0")
export QUICK=0
sh "$d/check_proofs.sh"
sh "$d/verdicts.sh"
sh "$d/bench.sh"
sh "$d/sensitivity.sh"
. "$d/env.sh"
python3 "$ART/scripts/report.py" all | tee "$OUT/summary.txt"
