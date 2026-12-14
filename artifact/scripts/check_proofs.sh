#!/bin/sh
# Claim: the theorems of §4–§6 are proved in Lean with no axioms beyond
# Lean's standard three (propext, Classical.choice, Quot.sound): no `sorry`
# (it shows up as sorryAx) and no native evaluation (Lean.ofReduceBool).
# The three theorems that mention Clight also use the Clight model's two
# axioms, CC.externalFunctionsSem and CC.inlineAssemblySem: uninterpreted
# meanings of external calls and inline assembly, as in CompCert.
#
#   check_proofs.sh          rebuild Keel's Lean development from scratch, then
#                            print the axioms of each main theorem
#   QUICK=1 check_proofs.sh  only print the axioms, using the build in the
#                            image (this re-checks no proof; it takes seconds)
#
# Writes $OUT/axioms.txt and $OUT/proofs.txt.
set -eu
. "$(dirname "$0")/env.sh"
cd "$KEEL"
log=$OUT/proofs.txt
: > "$log"
if [ "${QUICK:-0}" != 1 ]; then
	say "Rebuilding Keel's Lean development from scratch"
	# Removes only this project's build; the pinned Clight model it depends
	# on (.lake/packages) keeps its build.
	rm -rf .lake/build
	t0=$(date +%s)
	lake build 2>&1 | tail -3
	lake build Vbcf.Proof.ClightFinal Vbcf.Proof.CostFinal vbcf 2>&1 | tail -3
	t1=$(date +%s)
	echo "build time: $((t1 - t0)) s" | tee -a "$log"
fi
say "Axioms of the main theorems (Vbcf/Proof/Axioms.lean)"
lake env lean Vbcf/Proof/Axioms.lean | tee "$OUT/axioms.txt"
n=$(grep -c "depends on axioms" "$OUT/axioms.txt" || true)
bad=$(grep -c "sorryAx\|ofReduceBool\|trustCompiler" "$OUT/axioms.txt" || true)
extra=$(tr '\n' ' ' < "$OUT/axioms.txt" | grep -o "\[[^]]*\]" | tr -d '[] ' | tr ',' '\n' | sort -u |
	grep -v "^propext$\|^Classical.choice$\|^Quot.sound$\|^CC.externalFunctionsSem$\|^CC.inlineAssemblySem$" || true)
echo "theorems checked: $n of 6" | tee -a "$log"
echo "sorry or native evaluation: $bad" | tee -a "$log"
echo "axioms beyond Lean's three and the Clight model's two: ${extra:-none}" | tee -a "$log"
