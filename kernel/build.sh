#!/bin/sh
# Build an x86 kernel whose BPF verifier uses the verified checker.
# usage: build.sh <bpf-next checkout at 317a5df78f24> <BCF repo> <work dir>
# Leaves <work>/bzImage and <work>/bpftool/bpftool.
# Set CHECKER=bcf to build the same kernel with BCF's checker instead.
# PROFILE=debug (default) uses BCF's kernel configuration as is, which turns
# on KASAN, UBSAN and lockdep; PROFILE=prod turns those and the other lock
# and memory debugging off, as for the paper's verdicts and load times.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd); bcf=$(cd "$2" && pwd)
mkdir -p "$3"; w=$(cd "$3" && pwd)
j=${JOBS:-$(nproc)}
mkdir -p "$w/bpftool"
cp -a "$src" "$w/linux"
cd "$w/linux"

# BCF's patch sets 1-5, then the switch between the two checkers.
for p in "$bcf"/patches-kernel/set[1-5]:*/*.patch; do
  case $p in */0000-cover-letter.patch) continue;; esac
  patch -p1 -s --no-backup-if-mismatch < "$p"
done
patch -p1 -s < "$here/bpf-config-vbcf.patch"
cp "$here/../Vbcf/c/vbcf.c" "$here/../Vbcf/c/bcf_check_proof.h" kernel/bpf/

b=$w/build
mkdir -p "$b"
cp "$bcf/scripts/kernel-config" "$b/.config"
if [ "${CHECKER:-keel}" = bcf ]; then f=-d; else f=-e; fi
./scripts/config --file "$b/.config" $f BPF_VBCF
if [ "${PROFILE:-debug}" = prod ]; then
  ./scripts/config --file "$b/.config" -d KASAN -d UBSAN -d PROVE_LOCKING -d LOCKDEP \
    -d DEBUG_LOCK_ALLOC -d DEBUG_ATOMIC_SLEEP -d DEBUG_KMEMLEAK -d KCOV -d DEBUG_LIST \
    -d DEBUG_OBJECTS -d DEBUG_WW_MUTEX_SLOWPATH -d DEBUG_RT_MUTEXES -d DEBUG_SPINLOCK \
    -d DEBUG_MUTEXES -d DEBUG_RWSEMS -d DEBUG_VM
fi
make O="$b" olddefconfig
make O="$b" -j"$j" bzImage
cp "$b/arch/x86/boot/bzImage" "$w/bzImage"
make -C tools/bpf/bpftool -j"$j" feature-llvm=0 feature-libbfd=0 OUTPUT="$w/bpftool/"
