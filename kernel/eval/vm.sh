#!/bin/sh
# Boots BCF's VM image on a kernel, copy-on-write (-snapshot: the image file
# is never written), with <share> as 9p tag "share", ssh on
# 127.0.0.1:(10100+id), pinned to <host-cpus>.
# usage: vm.sh <id> <bzImage> <bookworm.img> <share> <host-cpus> <vcpus> <mem> <state-dir>
set -eu
id=$1; img=$2; disk=$3; share=$4; cpus=$5; n=$6; mem=$7; d=$8
mkdir -p "$d"
taskset -c "$cpus" qemu-system-x86_64 -name "vm$id" -m "$mem" -smp "$n" -cpu host \
	-kernel "$img" \
	-append "console=ttyS0 root=/dev/sda earlyprintk=serial net.ifnames=0 panic_on_warn=0" \
	-drive file="$disk",format=raw -snapshot \
	-net user,hostfwd=tcp:127.0.0.1:$((10100 + id))-:22 -net nic,model=e1000 \
	-virtfs local,path="$share",mount_tag=share,security_model=none,id=share \
	-enable-kvm -nographic -pidfile "$d/pid" > "$d/console.log" 2>&1 &
