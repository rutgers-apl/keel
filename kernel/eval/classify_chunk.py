#!/usr/bin/env python3
# In a guest, on either kernel: classify each object of <chunk>
# (lines: project group obj type) as BCF's load_prog.py does (handle_object:
# try the listed type, then every type in PROGRAM_TYPES until one loads;
# rejected = some attempt reached the verifier and failed, compat otherwise),
# but with BCF's benchmark command (no -d), a time limit per load, and the
# number of certificates each attempt sent to the checker (bcfck trace lines,
# present only in kernels built with the timing hook).  An object whose
# first attempt hits the time limit is recorded as rejected by timeout, and
# no other type is tried.
# usage: classify_chunk.py <chunk> <prog_dir> <out.jsonl>   (LOAD_TIMEOUT in s)
import os, sys, json, subprocess, time
sys.path.insert(0, "/share/BCF/scripts")
import load_prog as lp
lp.BPFTOOL = "/usr/local/sbin/bpftool"
chunk, prog_dir, out = sys.argv[1:4]
LIMIT = int(os.environ.get("LOAD_TIMEOUT", "600"))
TR = "/sys/kernel/tracing"
open(f"{TR}/buffer_size_kb", "w").write("65536")
def attempt(path, typ):
    cmd = lp.load_object(path, lp.sys_pin_dir(), typ, dry_run=True)
    open(f"{TR}/trace", "w").write("")
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=LIMIT)
        log, rc, to = (r.stdout or "") + (r.stderr or ""), r.returncode, False
    except subprocess.TimeoutExpired as e:
        log, rc, to = "", None, True
        subprocess.run(["pkill", "-9", "-f", "bpftool"], stderr=subprocess.DEVNULL)
        subprocess.run(["pkill", "-9", "-x", "cvc5"], stderr=subprocess.DEVNULL)
    secs = time.monotonic() - t0
    checks = sum(1 for l in open(f"{TR}/trace", errors="replace") if "bcfck" in l)
    lp.cleanup_pin_dir(lp.sys_pin_dir())
    if rc == 0: st = lp.STATUS_LOADED
    elif to or "END PROG LOAD LOG" in log: st = lp.STATUS_REJECT
    else: st = lp.STATUS_COMPAT
    return st, log, {"type": typ, "status": lp.status_str(st), "timeout": to,
                     "rc": rc, "checks": checks, "secs": round(secs, 2)}
with open(out, "a") as fo:
    for line in open(chunk):
        proj, group, obj, typ = line.split()
        typ = None if typ in ("-", "null") else typ
        path = os.path.join(prog_dir, proj, obj)
        tries = []
        st, log, rec = attempt(path, typ); tries.append(rec)
        final, ftype = st, typ
        if st != lp.STATUS_LOADED and rec["timeout"]:
            final, ftype = lp.STATUS_REJECT, typ
        elif st != lp.STATUS_LOADED:
            no_compat, rtype, final = False, None, None
            for t in lp.PROGRAM_TYPES:
                st, log, rec = attempt(path, t); tries.append(rec)
                if st == lp.STATUS_LOADED:
                    final, ftype = st, t; break
                if any(x in log for x in ("legacy map definitions", "is static and not supported")):
                    final, ftype = lp.STATUS_COMPAT, None; break
                if st == lp.STATUS_REJECT:
                    no_compat, rtype = True, t
            if final is None:
                final, ftype = (lp.STATUS_REJECT if no_compat else lp.STATUS_COMPAT), rtype
        fo.write(json.dumps({"obj": obj, "project": proj, "group": group, "status": lp.status_str(final),
                             "type": ftype, "attempts": tries}) + "\n"); fo.flush()
print("CHUNK-END", chunk)
