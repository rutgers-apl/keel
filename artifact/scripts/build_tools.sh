#!/bin/sh
# Builds everything the experiments run (the Docker image runs this once):
#   - the Lean development and its executables (bcfcheck, vbcf)
#   - Keel's user-space driver vbcf_c
#   - BCF's checker, as BCF's release build, once for timing and once with
#     peak-heap counting (MEM_PROFILE=1)
#   - Keel's benchmark driver (bench/keel_bench.c, the counterpart of BCF's
#     `-b` mode), once for timing and once with peak-heap counting, for the
#     checker as printed and for two variants made by bench/mkvariants.py:
#     nocompact (memory compaction never runs) and nocounters (the budget
#     counters removed).
set -eu
. "$(dirname "$0")/env.sh"
mkdir -p "$BIN"
cd "$KEEL"

say "Lean libraries and executables"
lake build
lake build vbcf bcfcheck

say "Keel's user-space driver"
# Vbcf/c/build.sh prints the C again from Lean; check it matches the
# committed file before building anything from it.
cp Vbcf/c/vbcf.c "$BIN/vbcf.c.committed"
sh Vbcf/c/build.sh
cmp Vbcf/c/vbcf.c "$BIN/vbcf.c.committed" && echo "  printed C identical to Vbcf/c/vbcf.c"

say "BCF's checker"
for v in time mem; do
	rm -rf "$BIN/bcfck-$v"
	cp -r "$BCF/bcf-checker" "$BIN/bcfck-$v"
	( cd "$BIN/bcfck-$v" && make clean >/dev/null 2>&1 || true
	  if [ $v = mem ]; then make RELEASE=1 MEM_PROFILE=1 >/dev/null; else make RELEASE=1 >/dev/null; fi )
	cp "$BIN/bcfck-$v/bcf-checker" "$BIN/bcf-$v"
	rm -rf "$BIN/bcfck-$v"
done

say "Keel's benchmark drivers"
python3 "$ART/bench/mkvariants.py" Vbcf/c/vbcf.c "$BIN/variants" >/dev/null
for var in base nocompact nocounters; do
	for v in time mem; do
		f=; [ $v = mem ] && f=-DKEEL_MEM_PROFILE
		cc -std=gnu11 -O2 -static $f -IEmbC/c -I"$BIN/variants/$var" \
			-o "$BIN/keel-$var-$v" "$ART/bench/keel_bench.c"
	done
done
ls "$BIN"
