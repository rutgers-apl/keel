# Keel: artifact for "A Verified In-Kernel Proof Checker for Proof-Carrying BPF" (PLDI 2027)

This artifact supports the paper's claims about Keel, a verified in-kernel
checker for the proof certificates of BCF (proof-carrying BPF).  It contains:

- the Lean development: the functional checker and its soundness proof (§4),
  EmbC and its relation to Clight, the checker written in EmbC with its
  refinement and safety proofs (§5) and its cost proof (§6);
- the C code printed from it (`Vbcf/c/vbcf.c`) and user-space drivers;
- BCF's checker and BCF's corpus of 1,891 proof certificates, at the commit
  the paper used, so the two checkers can be compared;
- scripts that rerun each experiment of §7 that does not need a kernel and set
  the results beside the paper's numbers.

The kernel experiments are not part of the push-button runs; see
[Claims the artifact does not support](#claims-the-artifact-does-not-support).

## Getting started (about 30 minutes)

**Requirements.** Docker on an x86-64 machine with at least 4 cores and
8 GB of memory, and about 8 GB of disk (a 1.3 GB download that
unpacks to 6.5 GB).  Timings in the paper come
from an AMD EPYC 7302P; any recent x86 machine shows the same trends.

1. Load the image (a few minutes):

   ```bash
   docker load -i keel-artifact-amd64.tar.gz
   ```

2. Start a container with a host folder for the results:

   ```bash
   mkdir -p results && docker run --rm -it -v "$PWD/results:/results" keel-artifact
   ```

3. Inside the container, run the quick check (under a minute; a few minutes
   on a slow machine):

   ```bash
   sh artifact/scripts/quick.sh
   ```

   It prints the axioms of the six main theorems, then runs every experiment
   on a sample of the corpus (one certificate in twenty plus the ten
   largest) and ends with a summary in `results/summary.txt`.  Each line
   gives a claim, the paper's number and the number measured here.  On the
   sample, counts are counts over the sample; timings should already show
   the same direction as the paper's.

The check succeeded if the axioms section says `sorry or native evaluation: 0`
and `axioms beyond Lean's three and the Clight model's two: none`, and the
summary shows Keel faster than BCF's checker.

## Step-by-step instructions

Run everything inside the container, from `/opt/keel`.  Each script writes
raw results to `/results` and prints its part of the summary.
`sh artifact/scripts/run_all.sh` runs all of them in order
(about 7 minutes on a 12-core machine, most of it rebuilding the proofs).
`python3 artifact/scripts/report.py all` prints the summary again from the
saved results.

| Script | Paper | Time |
| --- | --- | --- |
| `check_proofs.sh` | Theorems of §4–§6 | 7–11 min |
| `verdicts.sh` | §7, "Ability to verify proofs of real-world proof certificates" | under 2 min |
| `bench.sh` | §7, "Proof checking with Keel is faster than BCF", "Keel uses a bit more memory than BCF", and the figure of speedup by certificate size | under 2 min |
| `sensitivity.sh` | §7, "Sensitivity to design decisions", and the figure of peak memory above BCF's checker | under 1 min |
| `report.py loc` | §7, "Extending the checker and proof effort" | seconds |

Setting `QUICK=1` runs any script on the sample.  `CORES=1,2,3` chooses the
cores for the timing runs (default: all but core 0); `RUNS=` changes the
number of timed runs.

### 1. The proofs (`check_proofs.sh`)

Removes Keel's build, builds the development again, which re-checks every
proof, and prints the axioms each main theorem depends on
(`Vbcf/Proof/Axioms.lean`):

| Result | Lean theorem | File |
| --- | --- | --- |
| Soundness of the functional checker (§4) | `Bcf.checkBcf_sound` | `Bcf/Final.lean` |
| Refinement and safety of the EmbC checker (§5) | `Vbcf.Proof.vbcf_check_proof_sound'` | `Vbcf/Proof/Final.lean` |
| Cost bound (§6) | `Vbcf.Proof.vbcf_check_proof_sound_bounded` | `Vbcf/Proof/CostFinal.lean` |
| EmbC and Clight: equivalence on safe inputs | `EmbC.Clight.embc_clight_behavior_equivalence` | `EmbC/Clight.lean` |
| EmbC and Clight: Clight undefined behavior is modeled in EmbC | `EmbC.Clight.clight_ub_modeled_in_embc` | `EmbC/Clight.lean` |
| The checker's guarantees carried to Clight | `Vbcf.Proof.vbcf_check_proof_clight` | `Vbcf/Proof/ClightFinal.lean` |

Expected: each depends only on Lean's three standard axioms, `propext`,
`Classical.choice` and `Quot.sound`.  The three theorems about Clight also
depend on the two axioms of the Clight model,
`CC.externalFunctionsSem` and `CC.inlineAssemblySem`.  As in CompCert, these
leave the meaning of external calls and inline assembly uninterpreted.
A `sorry` would show up as `sorryAx`, and native
evaluation as `Lean.ofReduceBool`.  The repository README lists what the theorems
trust (the bit-vector semantics, the certificate decoder, the EmbC semantics,
the kernel API specifications, the C printer, the hand-written kernel glue,
the C compiler and Lean).

The image was also built with `artifact/scripts/build_tools.sh`, which
prints the C again from Lean and checks that it is identical to
`Vbcf/c/vbcf.c`, so the measured C is the C the proofs are about.

### 2. Verdicts (`verdicts.sh`)

Runs BCF's checker, Keel's C (`Vbcf/c/vbcf_c`) and the Lean functional
checker (`bcfcheck`) on every certificate.  Expected:

- both checkers accept the same 1,522 certificates;
- Keel accepts 16 more, which BCF's checker rejects because its constant
  evaluator does not handle every operator;
- BCF's checker accepts none that Keel rejects;
- Keel rejects none for running out of a budget or of memory.

The summary also compares the Lean checker with the C.  They disagree on
one certificate, `bench_8500`: the Lean checker accepts it and the C rejects it
(return value 22), as does BCF's checker.  The theorems allow this: they say
that when the C accepts, the certificate is a valid refutation, and they say
nothing about rejections.  The paper's counts are the C's.

### 3. Time and memory (`bench.sh`)

Uses BCF's own method (`scripts/bench_checker.py` in BCF's repository):
two warm-up runs, then ten timed runs of `<checker> -b <certificate>`,
counting only the time of the check call as each checker reports it.
`artifact/bench/keel_bench.c` gives Keel the same `-b` mode.  Peak heap is
counted the way BCF's `MEM_PROFILE` build counts it.  Expected, as trends:

- Keel is faster on nearly every certificate (on our test machine, on all
  1,522 that both accept).  The paper reports 3.6x as the
  geometric mean and 8.1x on the largest certificate both accept
  (`bench_1076`, 5.6 MB).
- The speedup by size follows the shape of the paper's figure: highest on the
  smallest certificates, lowest (2–3x) between about 10 KB and 200 KB, and
  highest again on the few largest.
  `results/speedup-by-size.dat` has the data.
- Keel's peak heap is slightly above BCF's: 13 KB against 10 KB at the
  median certificate, 9.54 MB against 8.48 MB on the largest.  Peak heap does
  not depend on the machine.

### 4. Sensitivity (`sensitivity.sh`)

`artifact/bench/mkvariants.py` edits the printed C to turn off memory
compaction (`nocompact`) or remove the budget counters (`nocounters`).
Expected:

- every variant returns Keel's verdict on every certificate;
- compaction runs on 27 certificates; without it the largest peaks at
  28.9 MB instead of 9.54 MB;
- the 27 take about 4% less time with compaction;
- without the counters the ten largest check about 2% faster.

The last two are small differences, so on a noisy machine they can come
out within noise; use `RUNS=` to add runs.

### 5. Proof size (`report.py loc`)

Counts lines: the refinement proof (`Vbcf/Proof` without the `Cost*`
files) and the cost proof (`Vbcf/Proof/Cost*`), and lists the 13 rewrite
entries added from cvc5 (ids 152–165 in `Bcf/Rw/Table.lean`).  The
refinement count is 52,397 lines here against the paper's 52,398.

## Claims the artifact does not support

- **In-kernel results** (§7): same verdicts on BCF's 1,588 objects, the 1.3x
  and 3.4x in-kernel speedups, and the 7.2% of steps BCF's in-kernel checker
  takes on trust.  These need two patched Linux kernels, BCF's VM image, an
  x86 host with KVM and many hours, so the Docker image does not run them.
  `kernel/eval/README.md` gives the recipe (kernel build, and a script that
  loads every object on both kernels and compares the verdicts) and the raw
  in-kernel measurements behind the timing claims, from the paper's machine.
- **Bugs in BCF's checker** (§7, the table of 13 bugs, and the forged
  certificate for rewrite 73): the forged certificates and the tools that
  build them are not included while our report to BCF's authors is
  pending.  The supplementary material describes each bug.  Keel's own
  rewrite table (`Bcf/Rw/Table.lean`, entries 73, 74 and 80) shows the
  side conditions that make those entries sound.
- **Fuzzing** (§7, 64 million mutated certificates): the fuzzing harness
  is not included.  It is a tool for finding bugs in BCF's checker, so it is
  held back with the forged certificates until our report to BCF's authors
  is out.
- **Lines added for the 13 cvc5 rewrites** (633 lines, a median of 35 per
  rule): these were counted when the rules were added; the final
  repository does not separate them.

## Reusing Keel

The repository README describes the layout.  To check certificates of your
own, use `.lake/build/bin/bcfcheck <file.bcf>` (Lean) or
`Vbcf/c/vbcf_c <file.bcf>` (C).  To add a rewrite, add an entry to
`Bcf/Rw/Table.lean` with its lemma in `Bcf/Rw/`, rebuild, and print the C
again with `sh Vbcf/c/build.sh`.

## Building the image yourself

From the repository root, with network access:

```bash
docker build -f artifact/Dockerfile -t keel-artifact .
```
