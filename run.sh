#!/bin/bash
# One-command run for a rented Ubuntu machine: builds all missing 218 trees on every core,
# then has Lean check the whole proof. Safe to re-run: finished squares are kept.
# Usage:  bash run.sh            (starts in the background, survives closing the browser)
#         bash run.sh status     (shows progress)
cd "$(dirname "$0")"; ROOT=$PWD
if [ "$1" = "status" ]; then
  python3 - <<'PY'
import os
D="lean/Bound/data218"; f=set(os.listdir(D)) if os.path.isdir(D) else set()
done=0; parts=[]
for k in range(64):
    if f"t{k}.ctree" in f: done+=1; continue
    if f"t{k}.top.jobs" in f:
        n=len(open(f"{D}/t{k}.top.jobs").read().rstrip("\n").split("\n")); c=sum(f"t{k}.c{i}.ctree" in f for i in range(n))
        if c==n: done+=1
        else: parts.append(f"{k}:{c}/{n}")
print(f"squares done: {done}/64")
if parts: print("split squares in progress (square:chunks done/total):", " ".join(parts))
PY
  echo "generators running: $(pgrep -fc 'python3 gen/gen[45].py')"
  tail -n 3 run.log 2>/dev/null; exit
fi
if [ "$1" = "stop" ]; then pkill -f "run.sh fg"; pkill -f "gen/gen[45].py"; echo stopped; exit; fi
if [ "$1" != "fg" ]; then setsid nohup bash "$ROOT/run.sh" fg > run.log 2>&1 < /dev/null & echo "Started. Check progress with:  bash $ROOT/run.sh status"; exit; fi
set -e
echo "== setup $(date)"
sudo apt-get -o DPkg::Lock::Timeout=900 update -qq && sudo apt-get -o DPkg::Lock::Timeout=900 install -y -qq python3-pip python3-numpy git curl >/dev/null
pip3 install --break-system-packages -q highspy
[ -x ~/.elan/bin/lake ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
echo "== trees $(date)"
mkdir -p lean/Bound/data218 logs
rm -f lean/Bound/data218/*.part
export BAS=1 ONE=1 SBIT=100 SB=10
# split plan: corners into ~256 chunks, other edge-ring and next-ring squares into ~64, inner squares whole
PLAN='import sys
d=lambda k: min(k%8,7-k%8,k//8,7-k//8)
corner=lambda k: k in (0,7,56,63)
for k in range(64): print(k, 8 if corner(k) else (6 if d(k)<=1 else 0))'
echo "-- tops"
python3 -c "$PLAN" | while read k D; do
  [ "$D" = 0 ] && continue
  [ -f lean/Bound/data218/t$k.ctree ] && continue
  [ -f lean/Bound/data218/t$k.top.ctree ] || echo "$k $D"
done | xargs -r -P"$(nproc)" -L1 sh -c 'python3 gen/gen5.py $0 218 lean/Bound/data218/t$0.top gen/lean_rules_kn/rules_$0.txt top $1 > logs/top$0.log 2>&1 && echo "top $0 done"' || true
echo "-- tasks"
python3 - > tasks.txt <<'PY'
import os
D="lean/Bound/data218"
d=lambda k: min(k%8,7-k%8,k//8,7-k//8)
out=[]
for k in sorted(range(64), key=lambda k:(d(k),-(k in (0,7,56,63)))):
    if os.path.exists(f"{D}/t{k}.ctree"): continue
    if os.path.exists(f"{D}/t{k}.top.jobs"):
        n=len(open(f"{D}/t{k}.top.jobs").read().rstrip("\n").split("\n"))
        out+=[f"C {k} {i}" for i in range(n) if not os.path.exists(f"{D}/t{k}.c{i}.ctree")]
    else: out.append(f"W {k}")
print("\n".join(out))
PY
echo "tasks: $(grep -c . tasks.txt)"
grep . tasks.txt | xargs -r -P"$(nproc)" -L1 sh -c 'if [ $0 = W ]; then python3 gen/gen4.py $1 218 lean/Bound/data218/t$1 gen/lean_rules_kn/rules_$1.txt > logs/t$1.log 2>&1 && echo "square $1 done"; else python3 gen/gen5.py $1 218 lean/Bound/data218/t$1.c$2 gen/lean_rules_kn/rules_$1.txt sub lean/Bound/data218/t$1.top.jobs $2 > logs/t$1c$2.log 2>&1 && echo "chunk $1.$2 done"; fi' || true
rm -f lean/Bound/data218/*.rows
echo "== lean $(date)"
cd lean && python3 gen_lean218.py
lake build Bound.Final218 2>&1 | grep -v deprecat | tail -n 5
cat > /tmp/ax.lean <<'L'
import Bound.Final218
#print axioms Bound.V218.reachable_white_le_218
L
lake env lean /tmp/ax.lean
echo "== FINISHED $(date)"
