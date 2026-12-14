#!/bin/sh
# Claim (§7, "Ability to verify proofs of real-world proof certificates"):
# outside the kernel, Keel and BCF's checker both accept the same 1,522 of
# the 1,891 certificates in BCF's repository; Keel accepts 16 more valid
# ones that BCF's checker rejects; no certificate is rejected for running
# out of a budget.
#
# Runs three checkers on every certificate:
#   bcf   BCF's checker (release build, `bcf-checker -b`)
#   keel  Keel's printed C (Vbcf/c/vbcf_c: return value 0 = accept,
#         2 = a budget ran out, 1 = out of memory)
#   lean  the Lean functional checker (bcfcheck), which the C refines
# Writes $OUT/verdicts.csv: certificate, bytes, BCF's status (0 = accepted),
# Keel's return value (0 = accepted), and the Lean checker's result (ACCEPT).
set -eu
. "$(dirname "$0")/env.sh"
say "Verdicts of three checkers on $(corpus_list | wc -l | tr -d ' ') certificates"
tmp=$(mktemp -d)
corpus_list > "$tmp/files"
export BIN KEEL
xargs -P "$JOBS" -n 1 sh -c '
	f=$1
	b=$("$BIN/bcf-time" -b "$f" 2>/dev/null | grep -o "\"status\": *-*[0-9]*" | grep -o -- "-*[0-9]*$" || echo err)
	k=$("$KEEL/Vbcf/c/vbcf_c" "$f" 2>/dev/null | awk "{print \$1}" || echo err)
	l=$("$KEEL/.lake/build/bin/bcfcheck" "$f" 2>/dev/null | head -1 | sed "s/^[^:]*: //" | awk "{print \$1}")
	echo "$(basename "$f"),$(wc -c < "$f" | tr -d " "),$b,$k,$l"
' _ < "$tmp/files" > "$tmp/raw.csv"
{
	echo "certificate,bytes,bcf_status,keel_return,lean_result"
	sort "$tmp/raw.csv"
} > "$OUT/verdicts.csv"
rm -rf "$tmp"
python3 "$ART/scripts/report.py" verdicts
