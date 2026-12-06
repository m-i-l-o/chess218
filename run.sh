#!/bin/bash
# One-command run for a rented Ubuntu machine: builds all missing 218 trees on every core,
# then has Lean check the whole proof. Safe to re-run: finished squares are kept.
# Usage:  bash run.sh            (starts in the background, survives closing the browser)
#         bash run.sh status     (shows progress)
cd "$(dirname "$0")"; ROOT=$PWD
if [ "$1" = "status" ]; then
  echo "trees done: $(ls lean/Bound/data218/*.ctree 2>/dev/null | wc -l)/64   running: $(pgrep -fc 'gen4.py' )"
  tail -n 5 run.log; exit
fi
if [ "$1" != "fg" ]; then setsid nohup bash "$ROOT/run.sh" fg > run.log 2>&1 < /dev/null & echo "Started. Check progress with:  bash $ROOT/run.sh status"; exit; fi
set -e
echo "== setup $(date)"
sudo apt-get -o DPkg::Lock::Timeout=900 update -qq && sudo apt-get -o DPkg::Lock::Timeout=900 install -y -qq python3-pip python3-numpy git curl >/dev/null
pip3 install --break-system-packages -q highspy
[ -x ~/.elan/bin/lake ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
echo "== trees $(date)"
mkdir -p lean/Bound/data218 logs
# hardest squares first: corners, then by distance from the edge
SQ=$(python3 -c "
import os
d=lambda k: min(k%8,7-k%8,k//8,7-k//8)
c=lambda k: (k%8 in (0,7)) + (k//8 in (0,7))
ks=[int(x) for x in os.environ.get('ONLY','').split()] or [k for k in range(64) if not os.path.exists(f'lean/Bound/data218/t{k}.ctree')]
print(' '.join(str(k) for k in sorted(ks,key=lambda k:(d(k),-c(k)))))")
echo "squares to build: $SQ"
export BAS=1 ONE=1 SBIT=100 SB=10
echo $SQ | tr ' ' '\n' | xargs -P"$(nproc)" -I{} sh -c 'python3 gen/gen4.py {} 218 lean/Bound/data218/t{} gen/lean_rules_kn/rules_{}.txt > logs/t{}.log 2>&1 && echo "square {} done $(date +%T)" || echo "square {} FAILED"'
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
