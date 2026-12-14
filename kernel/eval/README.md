# In-kernel experiments

The paper's §7 compares two Linux kernels that differ only in the proof
checker: one with BCF's checker and one with Keel.  These experiments need
an x86 Linux host with KVM, BCF's VM image (with its cvc5 and bpftool),
and many hours, so the artifact's Docker image does not run them.  This
folder holds the recipe and the data behind the paper's in-kernel claims.

## Kernels

Both kernels are bpf-next `317a5df78f24` (30 Dec 2025) with BCF's patch sets
1–5 and `../bpf-config-vbcf.patch`, built with BCF's kernel configuration
minus sanitizers and lock debugging:

```bash
git init bpf-next && cd bpf-next
git fetch --depth 1 https://git.kernel.org/pub/scm/linux/kernel/git/bpf/bpf-next.git 317a5df78f24bd77fb770a26eb85bf39620592e0
git checkout FETCH_HEAD && cd ..
```

```bash
CHECKER=bcf PROFILE=prod sh keel/kernel/build.sh bpf-next <BCF repo> build-bcf
```

```bash
CHECKER=keel PROFILE=prod sh keel/kernel/build.sh bpf-next <BCF repo> build-keel
```

Each build takes about 12 minutes with 14 jobs (two at once on a 32-thread
Xeon E5-2630 v3) and leaves `build-*/bzImage`.

## Verdicts on all 1,588 objects (`run_verdicts.sh`)

Claim (§7, "Ability to verify proofs of real-world proof certificates"):
on all 1,588 objects in BCF's repository, both kernels load the same 1,226
and reject the same 362.

`run_verdicts.sh` boots BCF's VM image (Zenodo record 17542583;
copy-on-write, the image file is not changed) on each kernel and loads
every object of `objects.txt` the way BCF's `scripts/load_prog.py` does:
the listed program type first, then every type until one loads.  Each load
has a time limit of 30 minutes, as in BCF's evaluation.  An object is
*loaded* if some attempt loads it, and *rejected* if the verifier rejects
it.  `classify_chunk.py` runs inside the guest; `summarize.py` compares the
two kernels.

```bash
sh keel/kernel/eval/run_verdicts.sh <work> build-bcf/bzImage build-keel/bzImage <BCF repo> 1 14
```

The arguments after the BCF repository are the first host core and the
number of VMs run at once (each VM gets one core and its SMT sibling).
`IMG=` points to `bookworm.img` if it is not in `<work>/imgs/`.
Loading all 1,588 objects on both kernels takes many hours: a few of
them take up to 30 minutes per load.  To try the setup first, set
`OBJECTS=` to a short list in the same format as `objects.txt`; with four
objects (`cilium` `clang-14_-O1_bpf_lxc.o`, two `calico` objects and one
`bpf-examples` `nat64_kern.o`) it finishes in about two minutes, and both
kernels load three and reject one.

## Load and check times on BCF's 361 programs (`data-361/`)

Claims (§7, "Proof checking with Keel is faster than BCF", and the share of
proof steps BCF's in-kernel checker does not check): in the kernel, Keel's
checking is faster and the speedup grows with certificate size; whole-program
load time does not change; 7.2% of the proof steps in BCF's in-kernel checker
are taken on trust.

These are timings, so they depend on the machine.  `data-361/` holds the raw
measurements from the paper's machine (AMD EPYC 7302P, 14 VMs of 2 vCPUs),
taken with BCF's own method (`load_prog.py --bench`: a warm-up and five timed
loads per object, pinned) on kernels like the ones above plus a hook that
records the time of each call of the checker:

| File | Contents |
| --- | --- |
| `prod-bcf.jsonl.gz`, `prod-keel.jsonl.gz` | one record per object: the warm-up and five runs, each with wall, user and system time, exit status, and every check (ns, certificate bytes, result) |
| `prod-*.dmesg.txt` | the guests' kernel-log lines matching sanitizer and warning keywords |
| `trusted-steps.jsonl.gz` | per object, the proof steps BCF's in-kernel checker accepted without checking |
| `analyze.py`, `summary.txt` | the summary, recomputed by `python3 analyze.py data-361 prod` |
| `accepted.txt` | the 361 objects |

The paper's in-kernel speedups over all 1,588 objects (1.3× in total) also
used the other 1,227 objects; their raw timings are not included.
