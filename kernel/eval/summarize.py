#!/usr/bin/env python3
"""Verdicts of the two kernels, from run_verdicts.sh's results.

usage: summarize.py <results-dir> [objects.txt]   (results: bcf/*.jsonl, keel/*.jsonl)

Paper, §7: on all 1,588 objects in BCF's repository both kernels load 1,226
and reject 362, and they never disagree.  Also lists objects that a kernel
did not reach (missing), loads that hit the time limit, and guest kernel-log
lines about sanitizers, warnings or bugs.
"""
import collections, glob, json, os, re, sys

# Boot banners and parameters that match the keywords but report nothing.
NOISE = re.compile(r"command line|sysctl parameter|trace_printk|\*\*\*|NOTICE NOTICE|debug use only|"
                   r"unsafe for production|function_trace|tracing buffer", re.I)

R = sys.argv[1]
V = {}
for k in ("bcf", "keel"):
    V[k] = {}
    for f in glob.glob(f"{R}/{k}/*.jsonl"):
        for line in open(f):
            r = json.loads(line)
            V[k][(r["project"], r["obj"])] = r
OBJ = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "objects.txt")
objs = [(l.split()[0], l.split()[2]) for l in open(OBJ)]
print(f"objects: {len(objs)}")
for k in ("bcf", "keel"):
    c = collections.Counter(V[k][o]["status"] for o in objs if o in V[k])
    to = sum(1 for o in objs if o in V[k] and any(a["timeout"] for a in V[k][o]["attempts"]))
    print(f"  {k:5s} kernel: {dict(c)}; not reached: {sum(1 for o in objs if o not in V[k])}; "
          f"objects with a load at the time limit: {to}")
both = [o for o in objs if o in V["bcf"] and o in V["keel"]]
dis = [o for o in both if V["bcf"][o]["status"] != V["keel"][o]["status"]]
load = sum(1 for o in both if V["bcf"][o]["status"] == V["keel"][o]["status"] == "loaded")
rej = sum(1 for o in both if V["bcf"][o]["status"] == V["keel"][o]["status"] == "rejected")
print(f"  loaded by both: {load} (paper 1,226); rejected by both: {rej} (paper 362); "
      f"disagreements: {len(dis)} (paper 0)")
for o in dis[:20]:
    print(f"    {o}: bcf {V['bcf'][o]['status']}, keel {V['keel'][o]['status']}")
for k in ("bcf", "keel"):
    lines = [l for f in glob.glob(f"{R}/{k}/*.dmesg") for l in open(f, errors="replace") if l.strip() and not NOISE.search(l)]
    print(f"  {k} guest kernel-log lines about sanitizers, warnings or bugs: {len(lines)}")
    for l in lines[:5]:
        print("    " + l.rstrip())
