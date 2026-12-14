#!/bin/bash
# Loads every object of objects.txt on a kernel with BCF's checker and on a
# kernel with Keel, and records each kernel's verdict (loaded, or rejected by
# the verifier).  Paper, §7: on all 1,588 objects both kernels load 1,226
# and reject 362.
#
# usage: run_verdicts.sh <work> <bzImage.bcf> <bzImage.keel> <BCF repo> <first-core> <slots>
#   <work>      results, VM state, queue (needs some GB for copy-on-write files)
#   <BCF repo>  BCF's repository: scripts/ (load_prog.py) and bpf-progs/
#   slot s runs one 2-vCPU VM at a time on host core <first-core>+s and that
#   core's SMT sibling (core + SIBLING).
# Needs BCF's VM image (Zenodo record 17542583) as $IMG, default
# <work>/imgs/bookworm.img, with its key next to it.
# objects.txt puts one of the 48 slowest objects (loads of 10-30 minutes) at
# the head of each of the first 48 chunks, so that no VM gets several.
# Environment: LOAD_TIMEOUT (s, default 1800, as BCF's evaluation),
# CHUNK (objects per VM boot, default 6), MEM (per VM, default 7G),
# SIBLING (offset of a core's SMT sibling, default nproc/2),
# OBJECTS (the object list, default objects.txt next to this script).
set -u
w=$1; kb=$2; kk=$3; bcf=$4; first=$5; nslots=$6
here=$(cd "$(dirname "$0")" && pwd)
IMG=${IMG:-$w/imgs/bookworm.img}; KEY=${KEY:-$(dirname "$IMG")/bookworm.id_rsa}
LOAD_TIMEOUT=${LOAD_TIMEOUT:-1800}; CHUNK=${CHUNK:-6}; MEM=${MEM:-7G}
SIBLING=${SIBLING:-$(( $(nproc) / 2 ))}; OBJECTS=${OBJECTS:-$here/objects.txt}
S=$w/share; Q=$w/run/queue; C=$w/run/claimed; L=$w/run/logs
export TMPDIR=$w/tmp            # qemu's -snapshot files go here, not to /tmp
mkdir -p "$Q" "$C" "$L" "$TMPDIR" "$S/results/bcf" "$S/results/keel" "$S/chunks" "$w/kernels"
cp "$kb" "$w/kernels/bzImage.bcf"; cp "$kk" "$w/kernels/bzImage.keel"
[ -d "$S/BCF/scripts" ] || { mkdir -p "$S/BCF"; cp -a "$bcf/scripts" "$bcf/bpf-progs" "$S/BCF/"; }
cp "$here/classify_chunk.py" "$S/"
if [ -z "$(ls -A "$Q")$(ls -A "$C")" ]; then
	split -l "$CHUNK" -d -a 3 "$OBJECTS" "$S/chunks/c"
	for f in "$S"/chunks/c*; do touch "$Q/$(basename "$f")"; done
fi

run_one() { # slot kernel chunk
	local s=$1 k=$2 ch=$3 id=$((20 + $1))
	local K="ssh -i $KEY -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o ConnectTimeout=3 -o LogLevel=ERROR -o ServerAliveInterval=30 -p $((10100 + id)) root@127.0.0.1"
	local c=$((first + s))
	sh "$here/vm.sh" "$id" "$w/kernels/bzImage.$k" "$IMG" "$S" "$c,$((c + SIBLING))" 2 "$MEM" "$w/vms/$id"
	local ok=0
	for i in $(seq 150); do $K true 2>/dev/null && { ok=1; break; }; sleep 2; done
	if [ $ok = 1 ]; then
		$K "mkdir -p /share; mount -t 9p -o trans=virtio,version=9p2000.L share /share" &&
		timeout 12h $K "cd /share && rm -f results/$k/$ch.jsonl && LOAD_TIMEOUT=$LOAD_TIMEOUT python3 classify_chunk.py chunks/$ch /share/BCF/bpf-progs results/$k/$ch.jsonl" >> "$L/slot$s.log" 2>&1
		echo "rc=$? $(date +%T) slot$s $k $ch" >> "$L/jobs.log"
		$K "dmesg | grep -iE 'kasan|ubsan|bug:|warning:|lockdep|oops|panic'" > "$S/results/$k/$ch.dmesg" 2>/dev/null
	else
		echo "BOOT-FAIL $(date +%T) slot$s $k $ch" >> "$L/jobs.log"
	fi
	kill "$(cat "$w/vms/$id/pid" 2>/dev/null)" 2>/dev/null
	while kill -0 "$(cat "$w/vms/$id/pid" 2>/dev/null)" 2>/dev/null; do sleep 1; done
}
worker() { # slot: take chunks from the queue; run each on both kernels, alternating the order
	local s=$1 it n
	while :; do
		it=""
		for f in $(ls "$Q" 2>/dev/null); do mv "$Q/$f" "$C/$f" 2>/dev/null && { it=$f; break; }; done
		[ -z "$it" ] && break
		n=${it#c}
		if [ $((10#$n % 2)) = 0 ]; then ord="bcf keel"; else ord="keel bcf"; fi
		for k in $ord; do run_one "$s" "$k" "$it"; done
	done
	echo "slot$s done $(date +%T)" >> "$L/jobs.log"
}
echo "start $(date) slots=$nslots first-core=$first timeout=$LOAD_TIMEOUT" >> "$L/jobs.log"
for s in $(seq 0 $((nslots - 1))); do worker "$s" & sleep 3; done
wait
echo "ALL-DONE $(date)" >> "$L/jobs.log"
python3 "$here/summarize.py" "$S/results" "$OBJECTS" | tee "$w/summary.txt"
