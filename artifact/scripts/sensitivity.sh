#!/bin/sh
# Claims (§7, "Sensitivity to design decisions"), turning features off in the
# printed C (bench/mkvariants.py):
#   - the variants return the same verdicts as Keel on all certificates;
#   - without compaction the peak heap on the largest certificate grows to
#     28.9 MB (BCF's checker: 8.48 MB; Keel: 9.54 MB) (figure of peak memory above BCF's);
#   - compaction runs on 27 certificates, which take 4% less time with it;
#   - without the budget counters, the ten largest certificates check 2%
#     faster in total.
# Writes $OUT/sens-mem/*.jsonl and $OUT/sens-time/*.jsonl.
set -eu
. "$(dirname "$0")/env.sh"
RUNS=${RUNS:-30}; WARMUP=${WARMUP:-3}
[ "${QUICK:-0}" = 1 ] && RUNS=${QRUNS:-5}
files=$(corpus_list)
say "Peak heap and verdicts of Keel, Keel without compaction, Keel without counters, BCF"
python3 "$ART/bench/bench.py" "$OUT/sens-mem" "$CORES" 1 0 \
	bcf="$BIN/bcf-mem" base="$BIN/keel-base-mem" nocompact="$BIN/keel-nocompact-mem" \
	nocounters="$BIN/keel-nocounters-mem" -- $files
# Time only where the variants can differ: the certificates on which
# compaction runs, and the ten largest certificates both checkers accept.
sel=$(python3 "$ART/scripts/report.py" sens-select)
say "Check time of the variants on $(echo "$sel" | wc -w | tr -d ' ') certificates, $RUNS runs"
python3 "$ART/bench/bench.py" "$OUT/sens-time" "$CORES" "$RUNS" "$WARMUP" \
	base="$BIN/keel-base-time" nocompact="$BIN/keel-nocompact-time" \
	nocounters="$BIN/keel-nocounters-time" -- $(for n in $sel; do echo "$CORPUS/$n"; done)
python3 "$ART/scripts/report.py" sensitivity
