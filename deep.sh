#!/bin/bash
# Re-split sub-pieces of re-split plans (pieces of pieces) that have run longer than MIN hours, and run the
# sub-sub-pieces on idle cores. merger.sh merges whichever finishes first.  Usage: bash deep.sh [min_hours]
cd "$(dirname "$0")"; ROOT=$PWD; D=lean/Bound/data218
if [ "$1" != "fg" ]; then
  pgrep -f "deep.sh fg" >/dev/null && { echo "deep.sh is already running (see deep.log)"; exit; }
  setsid nohup bash "$ROOT/deep.sh" fg "${1:-1.5}" > deep.log 2>&1 < /dev/null & echo "deep started; progress in $ROOT/deep.log"; exit
fi
MINH=$2; export BAS=1 ONE=1 SBIT=100 SB=10
TARGETS=${TARGETS:-$(ps -eo etimes,args | python3 -c "
import sys,re,os
for l in sys.stdin:
    p=l.split(None,1)
    if len(p)<2: continue
    m=re.search(r'^python3 gen/gen5.py (\d+) 218 lean/Bound/data218/(t\d+(?:\.s\d+)+)\.c(\d+) ', p[1])
    if m and float(p[0])>=$MINH*3600 and not os.path.exists(f'$D/{m.group(2)}.s{m.group(3)}.top.jobs'):
        print(f'{m.group(1)}:{m.group(2)}:{m.group(3)}')" | sort -u | tr '\n' ' ')}
echo "== $(date) targets (square:plan:piece): $TARGETS"
[ -z "$TARGETS" ] && { echo "nothing to do"; exit; }
for t in $TARGETS; do echo $t; done | xargs -r -P"$(nproc)" -I{} sh -c 'IFS=:; set -- $0; k=$1; pre=$2; j=$3; LEFTX=10 python3 gen/gen5.py $k 218 '$D'/$pre.s$j.top gen/lean_rules_kn/rules_$k.txt subtop '$D'/$pre.top.jobs $j 5 > logs/deep_${pre}_$j.log 2>&1 && echo "re-split $pre piece $j: $(grep -c . '$D'/$pre.s$j.top.jobs) sub-pieces"' {} || true
python3 - > deep_tasks.txt <<PY
import os
D="$D"
for t in "$TARGETS".split():
    k,pre,j=t.split(":"); jf=f"{D}/{pre}.s{j}.top.jobs"
    if not os.path.exists(jf) or os.path.exists(f"{D}/{pre}.c{j}.ctree"): continue
    n=len(open(jf).read().rstrip("\n").split("\n"))
    for l in range(n):
        if not os.path.exists(f"{D}/{pre}.s{j}.c{l}.ctree"): print(k,f"{pre}.s{j}",l)
PY
RUN=$(pgrep -fc "^python3 gen/"); P=$(( $(nproc) - RUN )); [ $P -lt 8 ] && P=8
echo "-- sub-pieces: $(grep -c . deep_tasks.txt), on $P cores"
grep . deep_tasks.txt | xargs -r -P$P -L1 sh -c 'python3 gen/gen5.py $0 218 '$D'/$1.c$2 gen/lean_rules_kn/rules_$0.txt sub '$D'/$1.top.jobs $2 > logs/deep_$1_c$2.log 2>&1 && echo "sub-piece $1.$2 done"' || true
echo "== done $(date)"
