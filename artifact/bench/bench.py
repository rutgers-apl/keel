#!/usr/bin/env python3
"""Time checkers on certificates with BCF's own user-space method.

BCF's scripts/bench_checker.py (function run_benchmark) runs
`<checker> -b <proof>` a few times as warm-up, then RUNS times, and records
the time of the check call that the checker itself reports, plus the
checker's peak heap when it is built to count it.  This script spreads the
certificates over pinned cores, one certificate at a time per core, and
runs every checker on a certificate back to back on the same core.

usage: bench.py <out-dir> <cores> <runs> <warmups> <name>=<checker> ... -- <proof> ...
  cores: comma-separated CPU numbers, e.g. 1,2,3
Writes <out-dir>/<name>.jsonl, one record per certificate.
"""
import json, multiprocessing as mp, os, sys

sys.path.insert(0, os.path.join(os.environ.get("BCF", "/opt/bcf"), "scripts"))
import bench_checker as bc  # noqa: E402

args = sys.argv[1:]
sep = args.index("--")
out, cores, runs, warm = args[0], [int(c) for c in args[1].split(",")], int(args[2]), int(args[3])
checkers = dict(a.split("=", 1) for a in args[4:sep])
proofs = args[sep + 1:]


def work(i):
    if hasattr(os, "sched_setaffinity"):
        os.sched_setaffinity(0, {cores[i]})
    res = []
    for p in proofs[i::len(cores)]:
        for name, ck in checkers.items():
            r = bc.run_benchmark(ck, p, runs=runs, warmup=warm)
            res.append({"checker": name, "proof": os.path.basename(p),
                        **(r or {"failed": True, "file_size": os.path.getsize(p)})})
    return res


if __name__ == "__main__":
    os.makedirs(out, exist_ok=True)
    with mp.Pool(len(cores)) as pool:
        allres = [r for rs in pool.map(work, range(len(cores))) for r in rs]
    for name in checkers:
        with open(f"{out}/{name}.jsonl", "w") as f:
            for r in allres:
                if r["checker"] == name:
                    f.write(json.dumps(r) + "\n")
    print(f"  {len(proofs)} certificates x {len(checkers)} checkers -> {out}")
