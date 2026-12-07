#!/bin/bash
# Every 10 minutes: merge any finished re-split into its parent at once and stop the original piece.
# Handles nested re-splits (deepest first): t7.s0.s3 merges into the plan t7.s0, t7.s0 into square t7.
# Usage: bash merger.sh      Progress: merger.log
cd "$(dirname "$0")"; ROOT=$PWD; D=lean/Bound/data218
if [ "$1" != "fg" ]; then
  pgrep -f "merger.sh fg" >/dev/null && { echo "merger is already running (see merger.log)"; exit; }
  setsid nohup bash "$ROOT/merger.sh" fg >> merger.log 2>&1 < /dev/null & echo "merger started; progress in $ROOT/merger.log"; exit
fi
while true; do
  for jf in $(ls $D/t*.s*.top.jobs 2>/dev/null | awk '{print gsub(/\.s/,"&"), $0}' | sort -rn | cut -d' ' -f2); do
    b=$(basename $jf .top.jobs); pre=${b%.s*}; i=${b##*.s}
    [ -f $D/$pre.c$i.ctree ] && continue
    n=$(grep -c . $jf); d=$(ls $D/$b.c*.ctree 2>/dev/null | wc -l)
    if [ "$d" -ge "$n" ] && python3 merge.py $D $pre $i; then
      pkill -f "data218/$pre.c$i " ; rm -f $D/$pre.c$i.ctree.part; echo "$(date +%H:%M) merged $pre piece $i"
    fi
  done
  sleep 600
done
