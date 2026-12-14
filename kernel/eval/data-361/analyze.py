#!/usr/bin/env python3
# Summarise the results of run_all.sh: either the node's layout
# (<results>/<kernel>/<chunk>.jsonl, .dmesg) or the repository's
# (<results>/<kernel>.jsonl.gz, <kernel>.dmesg.txt).
# usage: analyze.py <results-dir> [phase ...]
import json, glob, gzip, os, sys, statistics as st, random, re
NOISE = re.compile(r"command line|sysctl parameter|trace_printk|\*\*\*|NOTICE NOTICE|debug use only|unsafe for production|function_trace|tracing buffer", re.I)
R = sys.argv[1]; phases = sys.argv[2:] or ["prod", "debug"]
def load(k):
    d = {}
    files = [open(f) for f in glob.glob(f"{R}/{k}/*.jsonl")] or [gzip.open(f"{R}/{k}.jsonl.gz", "rt")]
    for f in files:
        for l in f:
            r = json.loads(l); d[r["obj"]] = r
    return d
def med(xs): return st.median(xs) if xs else float("nan")
def pct(xs, p):
    xs = sorted(xs); return xs[min(len(xs)-1, int(p*len(xs)))] if xs else float("nan")
def gmean(xs): 
    import math; return math.exp(sum(map(math.log, xs))/len(xs))
for ph in phases:
    B, K = load(f"{ph}-bcf"), load(f"{ph}-keel")
    objs = sorted(set(B) & set(K))
    print(f"== {ph}: {len(B)} objects on BCF's checker, {len(K)} on Keel, {len(objs)} on both")
    rows = []
    for o in objs:
        b, k = B[o], K[o]
        ok = lambda r: r["warmup_rc"] == 0 and all(x["rc"] == 0 for x in r["runs"])
        row = {"obj": o, "okb": ok(b), "okk": ok(k)}
        for tag, r in (("b", b), ("k", k)):
            row["wall"+tag] = med([x["real_time_us"] for x in r["runs"]]) / 1e6
            row["user"+tag] = med([x["user_time_us"] for x in r["runs"]]) / 1e6
            row["sys"+tag] = med([x["sys_time_us"] for x in r["runs"]]) / 1e6
            row["chk"+tag] = med([sum(c[0] for c in x["checks"]) for x in r["runs"]]) / 1e9
            row["np"+tag] = med([len(x["checks"]) for x in r["runs"]])
            row["errs"+tag] = sum(1 for x in r["runs"] for c in x["checks"] if c[2])
            row["per"+tag] = [c[0] for x in r["runs"] for c in x["checks"]]
            row["cv"+tag] = (st.pstdev([x["real_time_us"] for x in r["runs"]]) /
                             st.mean([x["real_time_us"] for x in r["runs"]]))
        rows.append(row)
    lb = sum(r["okb"] for r in rows); lk = sum(r["okk"] for r in rows)
    same = sum(r["okb"] == r["okk"] for r in rows)
    print(f"loaded in every run: BCF {lb}, Keel {lk}; same verdict {same}/{len(rows)}")
    print(f"proofs per load equal on {sum(r['npb']==r['npk'] for r in rows)}/{len(rows)} objects; "
          f"proofs per load (sum of medians): BCF {sum(r['npb'] for r in rows):.0f}, Keel {sum(r['npk'] for r in rows):.0f}")
    print(f"check errors: BCF {sum(r['errsb'] for r in rows)}, Keel {sum(r['errsk'] for r in rows)}")
    both = [r for r in rows if r["okb"] and r["okk"]]
    for f, name in (("wall", "load time (wall)"), ("user", "user (cvc5, bpftool)"), ("sys", "system (verifier+checker)"), ("chk", "checker")):
        tb = sum(r[f+"b"] for r in both); tk = sum(r[f+"k"] for r in both)
        print(f"  {name:28s} total of per-object medians: BCF {tb:9.2f} s   Keel {tk:9.2f} s   Keel/BCF {tk/tb:.3f}")
    ratios = [r["wallk"]/r["wallb"] for r in both]
    random.seed(1); boots = sorted(gmean(random.choices(ratios, k=len(ratios))) for _ in range(2000))
    print(f"  per-object load-time ratio Keel/BCF: geomean {gmean(ratios):.4f} (95% CI {boots[50]:.4f}-{boots[1949]:.4f}), "
          f"median {med(ratios):.4f}, min {min(ratios):.3f}, max {max(ratios):.3f}")
    print(f"  run-to-run variation of load time (median CV): BCF {med([r['cvb'] for r in both]):.4f}, Keel {med([r['cvk'] for r in both]):.4f}")
    shb = [r["chkb"]/r["wallb"] for r in both]; shk = [r["chkk"]/r["wallk"] for r in both]
    print(f"  checker share of load time: BCF median {med(shb)*100:.3f}% max {max(shb)*100:.2f}%; Keel median {med(shk)*100:.3f}% max {max(shk)*100:.2f}%")
    pb = [x for r in both for x in r["perb"]]; pk = [x for r in both for x in r["perk"]]
    for n, xs in (("BCF", pb), ("Keel", pk)):
        print(f"  per-proof check time {n:4s}: n={len(xs)} median {med(xs)/1e3:.1f} us  p99 {pct(xs,.99)/1e3:.1f} us  max {max(xs)/1e6:.2f} ms")
    slow = sorted(both, key=lambda r: -r["wallb"])[:5]
    print("  slowest objects (wall BCF / Keel s, checker BCF / Keel ms, proofs):")
    for r in slow:
        print(f"    {r['obj'][:55]:55s} {r['wallb']:7.2f} {r['wallk']:7.2f}  {r['chkb']*1e3:8.1f} {r['chkk']*1e3:8.1f}  {r['npb']:.0f}")
    bad = [r["obj"] for r in rows if not (r["okb"] and r["okk"])]
    if bad: print("  not loaded on some run:", bad[:20])
    for k in (f"{ph}-bcf", f"{ph}-keel"):
        dm = [l.strip() for f in glob.glob(f"{R}/{k}/*.dmesg") + glob.glob(f"{R}/{k}.dmesg.txt") for l in open(f) if l.strip() and not NOISE.search(l)]
        print(f"  dmesg lines of interest on {k}: {len(dm)}" + ("".join("\n    "+x[:140] for x in dm[:5])))
