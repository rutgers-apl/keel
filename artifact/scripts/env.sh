# Paths shared by the artifact scripts.  Inside the Docker image the defaults
# are right; outside it, set KEEL, BCF, BIN and OUT before running a script.
KEEL=${KEEL:-/opt/keel}          # this repository
BCF=${BCF:-/opt/bcf}             # BCF's repository (bcf-checker/, bcf-proofs/, scripts/)
BIN=${BIN:-/opt/bin}             # binaries made by build_tools.sh
OUT=${OUT:-/results}             # where results go (mount a host folder here)
CORPUS=${CORPUS:-$BCF/bcf-proofs}
ART=$KEEL/artifact
# Cores for the timing runs: all but core 0 unless CORES is set (e.g. CORES=1,2,3).
if [ -z "${CORES:-}" ]; then
	n=$(nproc 2>/dev/null || sysctl -n hw.ncpu)
	if [ "$n" -gt 1 ]; then CORES=$(seq -s, 1 $((n - 1))); else CORES=0; fi
fi
JOBS=${JOBS:-$(nproc 2>/dev/null || sysctl -n hw.ncpu)}
export KEEL BCF BIN OUT CORPUS ART CORES JOBS
mkdir -p "$OUT"

# The certificate list: every certificate of BCF's corpus, or with QUICK=1 a
# sample of one in twenty plus the ten largest (enough to see every trend).
corpus_list() {
	if [ "${QUICK:-0}" = 1 ]; then
		{ ls "$CORPUS"/*.bcf | sort | awk 'NR % 20 == 1'
		  ls -S "$CORPUS"/*.bcf | head -10; } | sort -u
	else
		ls "$CORPUS"/*.bcf | sort
	fi
}

say() { printf '\n== %s  (%s)\n' "$1" "$(date +%H:%M:%S)"; }
