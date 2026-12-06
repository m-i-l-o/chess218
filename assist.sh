#!/bin/bash
# Re-split long-running pieces and run the sub-pieces on idle cores, alongside the originals.
# Whichever finishes first wins: a finished re-split is merged in (merge.py) and the original is stopped.
# Usage: bash assist.sh [min_hours]      (default 2)   Progress: assist.log
cd "$(dirname "$0")"; ROOT=$PWD
if [ "$1" != "fg" ] && pgrep -f "assist.sh fg" >/dev/null; then echo "assist is already running (see assist.log); not starting another"; exit; fi
if [ "$1" != "fg" ]; then setsid nohup bash "$ROOT/assist.sh" fg "${1:-2}" > assist.log 2>&1 < /dev/null & echo "assist started; progress in $ROOT/assist.log"; exit; fi
MINH=${2:-2}; DD=lean/Bound/data218
export BAS=1 ONE=1 SBIT=100 SB=10
TARGETS=${TARGETS:-$(ps -eo etimes,args | python3 -c "
import sys,re,os
for l in sys.stdin:
    p=l.split(None,1)
    if len(p)<2: continue
    m=re.search(r'gen/gen5.py (\d+) 218 lean/Bound/data218/t\d+\.c(\d+) .* sub ', p[1])
    if m and int(p[0])>=$MINH*3600 and not os.path.exists(f'$DD/t{m.group(1)}.s{m.group(2)}.top.jobs'):
        print(f'{m.group(1)}:{m.group(2)}')
for f in os.listdir('$DD'):
    m=re.fullmatch(r't(\d+)\.s(\d+)\.top\.jobs', f)
    if m and not os.path.exists(f'$DD/t{m.group(1)}.c{m.group(2)}.ctree'): print(f'{m.group(1)}:{m.group(2)}')" | sort -u | tr '\n' ' ')}
echo "== $(date) targets (square:piece): $TARGETS"
[ -z "$TARGETS" ] && { echo "nothing to do"; exit; }
echo "-- re-splitting"
for t in $TARGETS; do echo "$t"; done | xargs -r -P"$(nproc)" -I{} sh -c 'k=${0%%:*}; i=${0##*:}; [ -f '$DD'/t$k.s$i.top.jobs ] || LEFTX=10 python3 gen/gen5.py $k 218 '$DD'/t$k.s$i.top gen/lean_rules_kn/rules_$k.txt subtop '$DD'/t$k.top.jobs $i 5 > logs/t${k}s${i}top.log 2>&1 && echo "re-split $k.$i: $(grep -c . '$DD'/t$k.s$i.top.jobs) sub-pieces"' {} || true
python3 - > assist_tasks.txt <<PY
import os
D="$DD"
for t in "$TARGETS".split():
    k,i=t.split(":")
    jf=f"{D}/t{k}.s{i}.top.jobs"
    if not os.path.exists(jf) or os.path.exists(f"{D}/t{k}.c{i}.ctree"): continue
    n=len(open(jf).read().rstrip("\n").split("\n"))
    for j in range(n):
        if not os.path.exists(f"{D}/t{k}.s{i}.c{j}.ctree"): print(k,i,j)
PY
RUN=$(pgrep -fc "^python3 gen/"); P=$(( $(nproc) - RUN )); [ $P -lt 8 ] && P=8
echo "-- sub-pieces: $(grep -c . assist_tasks.txt), on $P cores"
grep . assist_tasks.txt | xargs -r -P$P -L1 sh -c 'python3 gen/gen5.py $0 218 '$DD'/t$0.s$1.c$2 gen/lean_rules_kn/rules_$0.txt sub '$DD'/t$0.s$1.top.jobs $2 > logs/t$0s$1c$2.log 2>&1 && echo "sub-piece $0.$1.$2 done"' || true
echo "-- merging $(date)"
for t in $TARGETS; do k=${t%%:*}; i=${t##*:}
  if [ -f $DD/t$k.c$i.ctree ]; then echo "$k.$i: original finished first, re-split not needed"; continue; fi
  if python3 merge.py $DD $k $i; then pkill -f "data218/t$k.c$i " ; rm -f $DD/t$k.c$i.ctree.part; fi
done
echo "== done $(date)"
