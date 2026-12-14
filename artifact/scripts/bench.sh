#!/bin/sh
# Claims (§7, "Proof checking with Keel is faster than BCF" and "Keel uses a
# bit more memory than BCF"), outside the kernel:
#   - Keel is 3.6x faster per certificate (geometric mean) and 8.1x faster
#     on the largest certificate both accept (5.6 MB); the speedup by size
#     is the figure of median speedup by certificate size;
#   - peak heap at the median certificate: Keel 13 KB, BCF 10 KB; on the
#     largest, 9.54 MB against 8.48 MB.
# Method: BCF's own (bench/bench.py): RUNS timed runs after WARMUP warm-ups
# of `<checker> -b <proof>`; one certificate at a time per pinned core;
# then one run of the builds that count the peak heap.
# Writes $OUT/time/{bcf,keel}.jsonl and $OUT/mem/{bcf,keel}.jsonl.
set -eu
. "$(dirname "$0")/env.sh"
RUNS=${RUNS:-10}; WARMUP=${WARMUP:-2}
[ "${QUICK:-0}" = 1 ] && RUNS=${QRUNS:-3}
files=$(corpus_list)
say "Check time: $(echo "$files" | wc -l | tr -d ' ') certificates, $RUNS runs, cores $CORES"
python3 "$ART/bench/bench.py" "$OUT/time" "$CORES" "$RUNS" "$WARMUP" \
	bcf="$BIN/bcf-time" keel="$BIN/keel-base-time" -- $files
say "Peak heap: one run each"
python3 "$ART/bench/bench.py" "$OUT/mem" "$CORES" 1 0 \
	bcf="$BIN/bcf-mem" keel="$BIN/keel-base-mem" -- $files
python3 "$ART/scripts/report.py" bench
