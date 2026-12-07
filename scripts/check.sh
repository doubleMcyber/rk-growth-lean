#!/usr/bin/env bash
# Full check from a fresh clone: frozen statement hashes, Mathlib cache, build, axioms,
# source scan, controls. Run from the repository root:  bash scripts/check.sh
# Needs elan (or lean/lake v4.35.0 on PATH), git, curl, about 10 GB of disk and 8 GB of RAM.
# CONTROL_JOBS (default 4) sets how many controls are elaborated at once.
set -uo pipefail
cd "$(dirname "$0")/.."
CONTROL_JOBS=${CONTROL_JOBS:-4}
mkdir -p logs
fail=0
echo "== lean and lake"; lean --version; lake --version

echo "== frozen statement files"
sha256sum -c FREEZE.sha256 || { echo "RESULT FAIL frozen hash"; exit 1; }
man0=$(sha256sum lake-manifest.json)

echo "== Mathlib cache"
lake exe cache get || { echo "RESULT FAIL cache"; exit 1; }
echo "mathlib rev $(git -C .lake/packages/mathlib rev-parse HEAD)"

echo "== lake build (GrowLean)"
t0=$(date +%s)
lake build > logs/build.out 2>&1; rc=$?
echo "lake build rc=$rc wall $(( $(date +%s) - t0 )) s"
grep -E "^error|: error" logs/build.out | head -20
[ $rc -eq 0 ] || { tail -40 logs/build.out; echo "RESULT FAIL build"; exit 1; }
echo "axiom lines printed during the build: $(grep -cE 'depends on axioms|does not depend on any axioms' logs/build.out)"
echo "axiom lines outside propext, Classical.choice, Quot.sound:"
grep -E "depends on axioms" logs/build.out | sed 's/.*depends on axioms: \[\(.*\)\]/\1/' | tr ',' '\n' \
  | sed 's/ //g' | sort -u | grep -vxE "propext|Classical.choice|Quot.sound" && fail=1 || echo "none"

echo "== main theorems: types and axioms"
lake env lean scripts/Axioms.lean > logs/axioms.out 2>&1; rc=$?
cat logs/axioms.out
[ $rc -eq 0 ] || fail=1
grep "depends on axioms" logs/axioms.out | grep -vqE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" && fail=1

echo "== kernel replay of every module with leanchecker"
find GrowLean RK9 RK9Lower -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort > logs/modules.txt
xargs -P "$CONTROL_JOBS" -I{} sh -c 'lake env leanchecker {} > logs/replay-{}.out 2>&1; echo "{} rc=$?"' \
  < logs/modules.txt | sort > logs/replay.txt
echo "modules replayed: $(wc -l < logs/replay.txt), accepted: $(grep -c ' rc=0$' logs/replay.txt)"
grep -v ' rc=0$' logs/replay.txt && fail=1

echo "== source scan (sorry, admit, native_decide, axiom declarations, kernel bypass)"
grep -rnwE "sorry|admit|native_decide" GrowLean RK9 RK9Lower && fail=1 || echo "none"
grep -rnE "^\s*(private\s+)?axiom\s" GrowLean RK9 RK9Lower && fail=1 || echo "no axiom declarations"
grep -rnE "skipKernelTC|implemented_by|@\[extern|unsafe " GrowLean RK9 RK9Lower && fail=1 || echo "no kernel bypass"

echo "== controls (each must be rejected on its mathematical step)"
run_control() {
  f=$1; o=logs/control-$(basename "$f" .lean).out
  lake env lean "$f" > "$o" 2>&1; c=$?
  if [ $c -ne 0 ] && ! grep -qE "unknown (identifier|constant|namespace|module)|does not exist|unexpected token|object file .* does not exist|maximum recursion|deterministic\) timeout" "$o"; then v=REJECTED
  elif [ $c -eq 0 ]; then v=ACCEPTED; else v=BAD; fi
  echo "$(basename "$f") rc=$c $v $(grep -m1 'error' "$o" | cut -c1-160)"
}
export -f run_control
ls controls/*.lean | xargs -P "$CONTROL_JOBS" -I{} bash -c 'run_control {}' | sort > logs/controls.txt
cat logs/controls.txt
nrej=$(grep -c ' REJECTED ' logs/controls.txt); ntot=$(wc -l < logs/controls.txt)
echo "controls rejected: $nrej of $ntot"
[ "$nrej" -eq "$ntot" ] || fail=1

[ "$(sha256sum lake-manifest.json)" = "$man0" ] && echo "lake-manifest.json unchanged" || { echo "lake-manifest.json CHANGED"; fail=1; }
[ $fail -eq 0 ] && echo "RESULT PASS" || echo "RESULT FAIL"
