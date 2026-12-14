#!/bin/sh
# The kick-the-tires check, about 10 minutes: every experiment on a sample of
# the corpus (one certificate in twenty plus the ten largest), the axioms of
# the main theorems from the build in the image, and the summary.
set -eu
d=$(dirname "$0")
export QUICK=1
sh "$d/check_proofs.sh"
sh "$d/verdicts.sh"
sh "$d/bench.sh"
sh "$d/sensitivity.sh"
. "$d/env.sh"
python3 "$ART/scripts/report.py" all | tee "$OUT/summary.txt"
