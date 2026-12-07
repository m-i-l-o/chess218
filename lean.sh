#!/bin/bash
# Final step, once every square's trees are finished: cut oversized tree files into pieces Lean handles
# comfortably, write the Lean modules, check the whole proof, and print its axioms.
# Usage: bash lean.sh            (runs in the background; progress in lean.log)
cd "$(dirname "$0")"; ROOT=$PWD
if [ "$1" != "fg" ]; then
  pgrep -f "lean.sh fg" >/dev/null && { echo "lean.sh is already running (see lean.log)"; exit; }
  setsid nohup bash "$ROOT/lean.sh" fg > lean.log 2>&1 < /dev/null & echo "started; progress in $ROOT/lean.log"; exit
fi
export PATH=$HOME/.elan/bin:$PATH
D=lean/Bound/data218; MAXMB=${MAXMB:-30}
echo "== $(date) checking all 64 squares are finished"
python3 - <<'PY' || { echo "not all squares finished yet; run again later"; exit 1; }
import os, sys
D = "lean/Bound/data218"; missing = []
for k in range(64):
    if os.path.exists(f"{D}/t{k}.ctree"): continue
    jf = f"{D}/t{k}.top.jobs"
    if not os.path.exists(jf): missing.append(str(k)); continue
    n = len(open(jf).read().rstrip("\n").split("\n"))
    if any(not os.path.exists(f"{D}/t{k}.c{i}.ctree") for i in range(n)): missing.append(str(k))
print("missing squares:", " ".join(missing) or "none"); sys.exit(1 if missing else 0)
PY
echo "== $(date) cutting files over $MAXMB MB"
mkdir -p uncut
for f in $(find $D -name 't*.ctree' -size +${MAXMB}M | sort); do
  b=$(basename $f .ctree)
  if [[ $b =~ ^t([0-9]+)$ ]]; then python3 cut.py $D ${BASH_REMATCH[1]} $MAXMB
  elif [[ $b =~ ^t([0-9]+)\.c([0-9]+)$ ]]; then k=${BASH_REMATCH[1]}; i=${BASH_REMATCH[2]}; python3 cut.py $D $k $i $MAXMB && python3 merge.py $D $k $i --replace
  fi
  mv $D/*.uncut uncut/ 2>/dev/null
done
rm -f $D/*.rows $D/*.part $D/t*.s*.top.* 2>/dev/null
echo "== $(date) writing Lean modules"
cd lean && rm -f Bound/T218/*.lean && python3 gen_lean218.py
echo "== $(date) building (this is the long part)"
lake build Bound.Final218 Bound.Black218 2>&1 | grep -v deprecat | grep -E "error|✖|Build" | tail -n 20
cat > /tmp/ax.lean <<'L'
import Bound.Black218
#print axioms Bound.V218.reachable_white_le_218
#print axioms Bound.V218.reachable_le_218
L
echo "== $(date) axioms of the main theorem:"
lake env lean /tmp/ax.lean
echo "== FINISHED $(date)"
