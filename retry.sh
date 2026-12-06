#!/bin/bash
# Restart pieces whose generator crashed (their log has an error and no finished tree), in the background.
# Safe while run.sh is going: it skips anything finished or currently running.  Usage: bash retry.sh
cd "$(dirname "$0")"; export BAS=1 ONE=1 SBIT=100 SB=10
python3 - > retry_tasks.txt <<'PY'
import os, re, subprocess
D = "lean/Bound/data218"
running = subprocess.run(["pgrep", "-af", "gen/gen[45].py"], capture_output=True, text=True).stdout
out = []
for f in sorted(os.listdir("logs")):
    m = re.fullmatch(r"t(\d+)(?:c(\d+))?\.log", f)
    if not m: continue
    txt = open("logs/" + f).read()
    if "Error" not in txt: continue
    k, i = m.group(1), m.group(2)
    if i is None:
        if os.path.exists(f"{D}/t{k}.ctree") or f"data218/t{k} " in running: continue
        out.append(f"W {k}")
    else:
        if os.path.exists(f"{D}/t{k}.c{i}.ctree") or f"data218/t{k}.c{i} " in running: continue
        out.append(f"C {k} {i}")
print("\n".join(out))
PY
echo "restarting $(grep -c . retry_tasks.txt) crashed pieces: $(tr '\n' ' ' < retry_tasks.txt)"
setsid nohup sh -c 'grep . retry_tasks.txt | xargs -r -P16 -L1 sh -c '"'"'if [ $0 = W ]; then python3 gen/gen4.py $1 218 lean/Bound/data218/t$1 gen/lean_rules_kn/rules_$1.txt > logs/t$1.log 2>&1 && echo "square $1 done"; else python3 gen/gen5.py $1 218 lean/Bound/data218/t$1.c$2 gen/lean_rules_kn/rules_$1.txt sub lean/Bound/data218/t$1.top.jobs $2 > logs/t$1c$2.log 2>&1 && echo "chunk $1.$2 done"; fi'"'"' || true' > retry.log 2>&1 < /dev/null &
echo "started; progress in retry.log and in bash run.sh status"
