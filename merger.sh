#!/bin/bash
# Every 10 minutes: merge any finished re-split into its square at once and stop the original giant.
# Safe alongside assist.sh (a merge happens only once; later attempts find nothing to do).
# Usage: bash merger.sh      Progress: merger.log
cd "$(dirname "$0")"; ROOT=$PWD; D=lean/Bound/data218
if [ "$1" != "fg" ]; then
  pgrep -f "merger.sh fg" >/dev/null && { echo "merger is already running (see merger.log)"; exit; }
  setsid nohup bash "$ROOT/merger.sh" fg > merger.log 2>&1 < /dev/null & echo "merger started; progress in $ROOT/merger.log"; exit
fi
while true; do
  for jf in $D/t*.s*.top.jobs; do
    [ -f "$jf" ] || continue
    b=$(basename $jf .top.jobs); k=${b#t}; k=${k%%.*}; i=${b##*.s}
    [ -f $D/t$k.c$i.ctree ] && continue
    n=$(grep -c . $jf); d=$(ls $D/t$k.s$i.c*.ctree 2>/dev/null | wc -l)
    if [ "$d" -ge "$n" ] && python3 merge.py $D $k $i; then
      pkill -f "data218/t$k.c$i " ; rm -f $D/t$k.c$i.ctree.part; echo "$(date +%H:%M) merged square $k piece $i"
    fi
  done
  sleep 600
done
