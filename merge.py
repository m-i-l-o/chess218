"""Replace hole i of square k's top tree by the top tree of its re-split (t<k>.s<i>.top.*), when every
re-split piece is finished and the original piece is not. Nested hole 0 takes number i, nested hole j>0
takes number N+j-1 (N = old hole count). Files are renamed into the usual t<k>.c<n>.ctree names.
usage: python3 merge.py DIR k i   or   python3 merge.py DIR t<k>.s<i> j   (a piece of a re-split plan)"""
import os, sys
D, PRE, i = sys.argv[1], sys.argv[2], int(sys.argv[3]); REPLACE = "--replace" in sys.argv
if not PRE.startswith("t"): PRE = f"t{PRE}"      # "7" -> "t7"; nested plans pass e.g. "t7.s0"
def dec(path):
    out = []; acc = 0; sh = 0
    for ch in open(path).read():
        n = ord(ch)
        if 48 <= n < 112:
            v = n - 48
            if v < 32: out.append(acc + (v << sh)); acc = 0; sh = 0
            else: acc += (v - 32) << sh; sh += 5
    return out
def enc(nums):
    s = []
    for x in nums:
        while x >= 32: s.append(chr(80 + (x & 31))); x >>= 5
        s.append(chr(48 + x))
    s = "".join(s); return "\n".join(s[p:p + 4096] for p in range(0, len(s), 4096)) + "\n"
def walk(a, p, out, onhole):
    t = a[p]
    if t in (0, 1):
        k_ = a[p + 1]; q = p + 2
        for _ in range(k_):
            x = a[q]; q += 1 if x % 2 else 2
        out += a[p:q]
        if t == 0: return q
        m = a[q]; out += a[q:q + 1 + 2 * m]; return walk(a, q + 1 + 2 * m, out, onhole)
    if t == 2:
        out += a[p:p + 2]; q = walk(a, p + 2, out, onhole); return walk(a, q, out, onhole)
    if t == 3:
        onhole(a[p + 1], out); return p + 2
    raise ValueError(t)
top = f"{D}/{PRE}.top"; sub = f"{D}/{PRE}.s{i}.top"
jobs = open(top + ".jobs").read().rstrip("\n").split("\n"); N = len(jobs)
sjobs = open(sub + ".jobs").read().rstrip("\n").split("\n"); M = len(sjobs)
if os.path.exists(f"{D}/{PRE}.c{i}.ctree"):
    assert REPLACE, "original piece already finished; nothing to merge"
    os.replace(f"{D}/{PRE}.c{i}.ctree", f"{D}/{PRE}.c{i}.ctree.uncut")
assert all(os.path.exists(f"{D}/{PRE}.s{i}.c{j}.ctree") for j in range(M)), "re-split not finished"
num = lambda j: i if j == 0 else N + j - 1
nested = dec(sub + ".ctree")
def on_sub(h, out): out += [3, num(h)]
def on_top(h, out):
    if h == i:
        q = walk(nested, 0, out, on_sub); assert q == len(nested)
    else: out += [3, h]
a = dec(top + ".ctree"); out = []
assert walk(a, 0, out, on_top) == len(a)
jobs[i] = sjobs[0]; jobs += sjobs[1:]
open(top + ".ctree.new", "w").write(enc(out)); open(top + ".jobs.new", "w").write("\n".join(jobs) + "\n")
for j in range(M): os.replace(f"{D}/{PRE}.s{i}.c{j}.ctree", f"{D}/{PRE}.c{num(j)}.ctree")
os.replace(top + ".ctree.new", top + ".ctree"); os.replace(top + ".jobs.new", top + ".jobs")
for x in (".ctree", ".jobs"): os.replace(sub + x, sub + x + ".merged")   # so nothing treats this plan as pending
print(f"merged {PRE} piece {i}: {M} sub-pieces, now {len(jobs)} pieces")
