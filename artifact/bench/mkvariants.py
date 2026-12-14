#!/usr/bin/env python3
"""Make measurement-only variants of the printed checker Vbcf/c/vbcf.c.
usage: mkvariants.py <vbcf.c> <outdir>
Variants (each <outdir>/<name>/vbcf.c):
  base          unchanged
  gap<N>        COMPACT_GAP = N words (compaction threshold)
  nocompact     COMPACT_GAP = 2^32-1: compaction never runs (prepass still runs)
  nocounters    every work/memory budget check and decrement removed
  nocount-nocompact  both
"""
import re, sys, os
src = open(sys.argv[1]).read(); out = sys.argv[2]
def put(name, text):
    os.makedirs(f"{out}/{name}", exist_ok=True)
    open(f"{out}/{name}/vbcf.c", "w").write(text)
def gap(text, n):
    t, k = re.subn(r"#define COMPACT_GAP \d+u", f"#define COMPACT_GAP {n}u", text)
    assert k == 1; return t
# a budget check immediately followed by the decrement it guards
PAT = re.compile(
    r"(?<=\n)(\t+)if \(st->(work|mem) (?:== 0u|< [^\n]+)\) \{\n"
    r"\1\tst->err = ERR_LIMIT;\n"
    r"(?:\1\t[^\n]*\n)*?"          # e.g. kvfree(fw);
    r"\1\treturn 0u;\n"
    r"\1\}\n"
    r"\1st->\2 = st->\2 - [^\n]+;\n")
def nocounters(text):
    t, k = PAT.subn("", text)
    nw = len(re.findall(r"st->work = st->work -", t)); nm = len(re.findall(r"st->mem = st->mem -", t))
    assert nw == 0 and nm == 0, (nw, nm)
    # tick/spend now read `{ return 1u; }`; check
    assert re.search(r"static u32 tick\(struct ck \*st\)\n\{\n\treturn 1u;\n\}", t), "tick not emptied"
    assert re.search(r"static u32 spend\(struct ck \*st, u32 k\)\n\{\n\treturn 1u;\n\}", t), "spend not emptied"
    print(f"nocounters: removed {k} budget sites")
    return t
put("base", src)
for n in (4096, 16384, 65536, 262144, 1048576, 4194304):
    put(f"gap{n}", gap(src, n))
put("nocompact", gap(src, 4294967295))
nc = nocounters(src)
put("nocounters", nc)
put("nocount-nocompact", gap(nc, 4294967295))
