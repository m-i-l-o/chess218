#!/bin/bash
# Clean up duplicate runs: stop leftover schedulers, stop pieces running twice (and re-runs of finished
# pieces), delete their partial files, verify every finished tree, delete damaged ones, then start exactly
# one copy of every missing piece on the free cores.  Usage: bash repair.sh   (prints a summary; log: fill.log)
cd "$(dirname "$0")"; D=lean/Bound/data218; export BAS=1 ONE=1 SBIT=100 SB=10
echo "== stopping leftover schedulers"; pkill -f "assist.sh fg"; pkill -f "deep.sh fg"; pkill -x xargs; sleep 2
echo "== stopping duplicate / pointless runs"
ps -eo pid,args | python3 -c "
import sys,re,os,collections
by=collections.defaultdict(list)
for l in sys.stdin:
    m=re.match(r'\s*(\d+) python3 gen/gen[45].py \d+ 218 ($D/\S+) ', l)
    if m: by[m.group(2)].append(int(m.group(1)))
for out,pids in by.items():
    if len(pids)>1 or os.path.exists(out+'.ctree'):
        for p in pids: os.kill(p,15)
        print('stopped', os.path.basename(out), len(pids), 'copies' if len(pids)>1 else '(already finished)')
        try: os.remove(out+'.ctree.part')
        except FileNotFoundError: pass
"
sleep 2
echo "== verifying finished trees (a few minutes)"; python3 verify.py $D --delete
echo "== starting missing pieces"
python3 - > fill_tasks.txt <<'PY'
import os, re, subprocess
D = "lean/Bound/data218"
run = subprocess.run(["pgrep", "-af", "^python3 gen/"], capture_output=True, text=True).stdout
files = set(os.listdir(D))
for f in sorted(files):
    m = re.fullmatch(r"(t(\d+)(?:\.s\d+)*)\.top\.jobs", f)
    if not m: continue
    pre, k = m.group(1), m.group(2)
    pm = re.fullmatch(r"(.*)\.s(\d+)", pre)            # a re-split plan: skip if its parent piece is done
    if pm and f"{pm.group(1)}.c{pm.group(2)}.ctree" in files: continue
    if not pm and f"t{k}.ctree" in files: continue
    jobs = open(f"{D}/{f}").read().rstrip("\n").split("\n")
    for j in range(len(jobs)):
        out = f"{D}/{pre}.c{j}"
        if f"{pre}.c{j}.ctree" in files or f"{pre}.s{j}.top.jobs" in files: continue
        if f"{out} " in run: continue
        print(k, pre, j)
PY
RUN=$(pgrep -fc "^python3 gen/"); P=$(( $(nproc) - RUN )); [ $P -lt 8 ] && P=8
echo "missing pieces to start: $(grep -c . fill_tasks.txt) on up to $P cores: $(awk '{printf "%s.c%s ", $2, $3}' fill_tasks.txt)"
setsid nohup sh -c 'grep . fill_tasks.txt | xargs -r -P'$P' -L1 sh -c "python3 gen/gen5.py \$0 218 '$D'/\$1.c\$2 gen/lean_rules_kn/rules_\$0.txt sub '$D'/\$1.top.jobs \$2 > logs/fill_\$1_c\$2.log 2>&1 && echo piece \$1.c\$2 done" || true' > fill.log 2>&1 < /dev/null &
echo "== done; progress in fill.log, merges in merger.log"
