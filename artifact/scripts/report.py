#!/usr/bin/env python3
"""Summarises the results in $OUT and sets them beside the paper's numbers.

usage: report.py verdicts | bench | sens-select | sensitivity | loc | all

Timings depend on the machine: the paper's come from an AMD EPYC 7302P.
What should hold on any machine is the direction and rough size of each
comparison (Keel faster, the speedup growing with certificate size, Keel a
little above BCF's peak heap, compaction cutting the peak on the largest
certificates).  Counts (verdicts, certificates, lines) should match exactly
on the full corpus; with QUICK=1 they are counts over the sample.
"""
import csv, glob, json, math, os, statistics as st, sys

OUT = os.environ.get("OUT", "/results")
KEEL = os.environ.get("KEEL", "/opt/keel")
QUICK = os.environ.get("QUICK", "0") == "1"


def jl(path):
    with open(path) as f:
        return {r["proof"]: r for r in map(json.loads, f)}


def med(r):
    return st.median(r["all_times"])


def gmean(xs):
    return math.exp(sum(map(math.log, xs)) / len(xs))


def row(claim, paper, ours, note=""):
    print(f"  {claim:58s} paper: {paper:>12s}   here: {ours:>12s}  {note}")


def head(title):
    print(f"\n{title}" + ("   [QUICK=1: sample of the corpus]" if QUICK else ""))


def ok(r):
    return r.get("status") == 0 and not r.get("failed")


# ---------------------------------------------------------------- verdicts
def verdicts():
    rows = list(csv.DictReader(open(f"{OUT}/verdicts.csv")))
    bcf = {r["certificate"] for r in rows if r["bcf_status"] == "0"}
    keel = {r["certificate"] for r in rows if r["keel_return"] == "0"}
    lean = {r["certificate"] for r in rows if r["lean_result"] == "ACCEPT"}
    budget = [r["certificate"] for r in rows if r["keel_return"] == "2"]
    nomem = [r["certificate"] for r in rows if r["keel_return"] == "1"]
    head("Verdicts (verdicts.sh; §7 'Ability to verify proofs of real-world proof certificates')")
    row("certificates in BCF's repository", "1,891", f"{len(rows):,}")
    row("accepted by both checkers", "1,522", f"{len(bcf & keel):,}")
    row("accepted by Keel only (BCF's evaluator gives up)", "16", f"{len(keel - bcf)}")
    row("accepted by BCF's checker only", "0", f"{len(bcf - keel)}")
    row("rejected by Keel because a budget ran out", "0", f"{len(budget)}")
    row("rejected by Keel for lack of memory", "0", f"{len(nomem)}")
    row("Lean checker and printed C disagree", "-", f"{len(lean ^ keel)}",
        "(README: expected 1, bench_8500)" if not QUICK else "")
    for n in sorted(lean ^ keel):
        print(f"      {n}: Lean {'accepts' if n in lean else 'rejects'}, C {'accepts' if n in keel else 'rejects'}")


# ------------------------------------------------------------------- bench
def bench():
    T = {k: jl(f"{OUT}/time/{k}.jsonl") for k in ("bcf", "keel")}
    M = {k: jl(f"{OUT}/mem/{k}.jsonl") for k in ("bcf", "keel")}
    both = [n for n in T["bcf"] if ok(T["bcf"][n]) and ok(T["keel"].get(n, {}))]
    ratio = {n: med(T["bcf"][n]) / med(T["keel"][n]) for n in both if med(T["keel"][n]) > 0 and med(T["bcf"][n]) > 0}
    big = max(both, key=lambda n: T["bcf"][n]["file_size"])
    head("User-space checking time (bench.sh; §7 'Proof checking with Keel is faster than BCF')")
    row("speedup per certificate, geometric mean", "3.6x", f"{gmean(list(ratio.values())):.1f}x")
    row(f"speedup on the largest both accept ({T['bcf'][big]['file_size']/1e6:.1f} MB, {big})", "8.1x",
        f"{med(T['bcf'][big]) / med(T['keel'][big]):.1f}x")
    row("total time on the certificates both accept, BCF / Keel", "5.81 / 0.72 s",
        f"{sum(med(T['bcf'][n]) for n in both)/1e6:.2f} / {sum(med(T['keel'][n]) for n in both)/1e6:.2f} s")
    # the figure: median speedup by certificate size, sizes in powers of two
    paper = {181: 4.859, 362: 4.292, 724: 4.160, 1448: 3.235, 2896: 3.372, 5793: 3.426, 11585: 2.873,
             23170: 2.716, 46341: 2.543, 92682: 2.969, 185364: 3.190, 370728: 6.338, 741455: 5.840,
             1482910: 6.393, 2965821: 13.663, 5931642: 12.896}
    b = {}
    for n, r in ratio.items():
        b.setdefault(int(math.log2(T["bcf"][n]["file_size"])), []).append(r)
    print("    figure 'median speedup over BCF's checker by certificate size':")
    print("      size bucket   certificates   paper   here")
    with open(f"{OUT}/speedup-by-size.dat", "w") as f:
        f.write("bytes median n\n")
        for e in sorted(b):
            mid = round(2 ** (e + 0.5))
            f.write(f"{mid} {st.median(b[e]):.3f} {len(b[e])}\n")
            p = paper.get(mid)
            print(f"      {mid:>10,} B   {len(b[e]):>12}   {(f'{p:.1f}x' if p else '-'):>5}   {st.median(b[e]):.1f}x")
    head("Peak heap (bench.sh; §7 'Keel uses a bit more memory than BCF')")
    mb = [n for n in M["bcf"] if ok(M["bcf"][n]) and ok(M["keel"].get(n, {}))]
    row("median certificate, Keel / BCF", "13 / 10 KB",
        f"{st.median(M['keel'][n]['memory_bytes'] for n in mb)/1e3:.0f} / "
        f"{st.median(M['bcf'][n]['memory_bytes'] for n in mb)/1e3:.0f} KB")
    if big in M["keel"]:
        row(f"largest both accept ({big}), Keel / BCF", "9.54 / 8.48 MB",
            f"{M['keel'][big]['memory_bytes']/1e6:.2f} / {M['bcf'][big]['memory_bytes']/1e6:.2f} MB")


# ------------------------------------------------------------- sensitivity
def sens_mem():
    return {os.path.basename(p)[:-6]: jl(p) for p in glob.glob(f"{OUT}/sens-mem/*.jsonl")}


def compaction_runs(M):
    return sorted(n for n in M["base"] if ok(M["base"][n]) and ok(M["bcf"].get(n, {}))
                  and M["nocompact"][n]["memory_bytes"] != M["base"][n]["memory_bytes"])


def ten_largest(M):
    both = [n for n in M["base"] if ok(M["base"][n]) and ok(M["bcf"].get(n, {}))]
    return sorted(both, key=lambda n: M["base"][n]["file_size"], reverse=True)[:10]


def sens_select():
    M = sens_mem()
    print(" ".join(sorted(set(compaction_runs(M)) | set(ten_largest(M)))))


def sensitivity():
    M = sens_mem()
    T = {os.path.basename(p)[:-6]: jl(p) for p in glob.glob(f"{OUT}/sens-time/*.jsonl")}
    head("Sensitivity (sensitivity.sh; §7 'Sensitivity to design decisions')")
    names = list(M["base"])
    same = all(M[v][n].get("status") == M["base"][n].get("status") for v in ("nocompact", "nocounters") for n in names)
    row("variants give Keel's verdict on every certificate", "yes", "yes" if same else "NO")
    big = ten_largest(M)[0]
    row(f"peak heap on the largest ({big}): no compaction / Keel / BCF", "28.9/9.54/8.48",
        f"{M['nocompact'][big]['memory_bytes']/1e6:.1f}/{M['base'][big]['memory_bytes']/1e6:.2f}/"
        f"{M['bcf'][big]['memory_bytes']/1e6:.2f}", "MB")
    runs = compaction_runs(M)
    row("certificates on which compaction runs", "27", f"{len(runs)}")
    tb, tn = sum(med(T["base"][n]) for n in runs), sum(med(T["nocompact"][n]) for n in runs)
    row("time saved on them by compaction", "4%", f"{100 * (1 - tb / tn):.0f}%",
        f"({tb/1e3:.1f} vs {tn/1e3:.1f} ms)")
    top = ten_largest(M)
    tb, tc = sum(med(T["base"][n]) for n in top), sum(med(T["nocounters"][n]) for n in top)
    row("ten largest: faster without the counters", "2%", f"{100 * (1 - tc / tb):.1f}%")
    print("    figure 'peak memory above BCF's checker' (MB above BCF's peak), certificates where compaction runs:")
    print("      certificate                         size MB   Keel   no compaction")
    for n in sorted(runs, key=lambda n: M["base"][n]["file_size"]):
        e = lambda v: (M[v][n]["memory_bytes"] - M["bcf"][n]["memory_bytes"]) / 1e6
        print(f"      {n:34s} {M['base'][n]['file_size']/1e6:7.2f}   {e('base'):5.2f}   {e('nocompact'):6.2f}")


# --------------------------------------------------------------------- loc
def loc():
    def lines(pat):
        return sum(sum(1 for _ in open(p)) for p in glob.glob(os.path.join(KEEL, pat)))
    proof = [p for p in glob.glob(os.path.join(KEEL, "Vbcf/Proof/*.lean"))]
    cost = sum(sum(1 for _ in open(p)) for p in proof if os.path.basename(p).startswith("Cost"))
    axioms = sum(1 for _ in open(os.path.join(KEEL, "Vbcf/Proof/Axioms.lean")))
    refine = sum(sum(1 for _ in open(p)) for p in proof if not os.path.basename(p).startswith("Cost")) - axioms
    head("Proof size (report.py loc; §7 'Extending the checker and proof effort')")
    row("refinement proof, lines (Vbcf/Proof minus Cost*, Axioms)", "52,398", f"{refine:,}")
    row("cost proof, lines (Vbcf/Proof/Cost*)", "12,863", f"{cost:,}")
    added = sorted({int(l.split("|")[1].split("=>")[0]) for l in open(os.path.join(KEEL, "Bcf/Rw/Table.lean"))
                    if l.strip().startswith("| 1") and "=>" in l and l.split("|")[1].split("=>")[0].strip().isdigit()
                    and int(l.split("|")[1].split("=>")[0]) >= 152})
    row("rewrite entries added from cvc5 (Bcf/Rw/Table.lean, ids >= 152)", "13", f"{len(added)}",
        f"ids {added[0]}-{added[-1]}" if added else "")


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    fns = {"verdicts": verdicts, "bench": bench, "sens-select": sens_select, "sensitivity": sensitivity, "loc": loc}
    if what == "all":
        for k, need in (("verdicts", "verdicts.csv"), ("bench", "time/keel.jsonl"),
                        ("sensitivity", "sens-time/base.jsonl"), ("loc", None)):
            if need is None or os.path.exists(f"{OUT}/{need}"):
                fns[k]()
            else:
                print(f"\n({k}: no results yet in {OUT})")
    else:
        fns[what]()
