"""Cut a finished tree that is too big for Lean into a top tree plus pieces of at most about TARGET MB,
without recomputing anything.
  python3 cut.py DIR k TARGET_MB        whole square t<k>.ctree -> t<k>.top.ctree/.jobs + t<k>.c<j>.ctree
  python3 cut.py DIR k i TARGET_MB      piece t<k>.c<i>.ctree  -> t<k>.s<i>.top.* + t<k>.s<i>.c<j>.ctree
                                         (then: python3 merge.py DIR k i --replace)"""
import os, sys
from array import array
sys.setrecursionlimit(1000000)
NV = 4807; LO = [0] * NV; HI = [8 if 4736 <= j < 4741 else 1 for j in range(NV)]
def dec(path):
    out = array('q'); acc = 0; sh = 0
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
def cert_end(a, p):
    k = a[p]; q = p + 1
    for _ in range(k): q += 1 if a[q] % 2 else 2
    return q
def node_end(a, p, ends):
    t = a[p]
    if t == 0: q = cert_end(a, p + 1)
    elif t == 1:
        q = cert_end(a, p + 1); m = a[q]; q = node_end(a, q + 1 + 2 * m, ends)
    elif t == 2: q = node_end(a, node_end(a, p + 2, ends), ends)
    else: raise ValueError(f"unexpected tag {t} at {p}")
    ends[p] = q; return q
D = sys.argv[1]; k = int(sys.argv[2])
if len(sys.argv) == 5:
    i = int(sys.argv[3]); target = float(sys.argv[4]); src = f"{D}/t{k}.c{i}.ctree"; out = f"{D}/t{k}.s{i}"
    ch = open(f"{D}/t{k}.top.jobs").read().rstrip("\n").split("\n")[i].split()
else:
    i = None; target = float(sys.argv[3]); src = f"{D}/t{k}.ctree"; out = f"{D}/t{k}"; ch = []
lo = LO[:]; hi = HI[:]
for a_ in range(0, len(ch), 2): lo[int(ch[a_])] = hi[int(ch[a_])] = int(ch[a_ + 1])
a = dec(src); ends = {}
assert node_end(a, 0, ends) == len(a)
limit = target * 1e6 / 2.3          # numbers per piece (about 2.3 characters each)
top = array('q'); jobs = []; pieces = []
def fixed(lo, hi): return " ".join(f"{j} {lo[j]}" for j in range(NV) if lo[j] == hi[j] and LO[j] != HI[j])
def walk(p, lo, hi, first):
    if not first and ends[p] - p <= limit:
        top.extend([3, len(jobs)]); jobs.append(fixed(lo, hi)); pieces.append((p, ends[p])); return
    t = a[p]
    if t == 0: top.extend(a[p:ends[p]]); return
    if t == 1:
        q = cert_end(a, p + 1); m = a[q]; top.extend(a[p:q + 1 + 2 * m])
        lo2 = lo[:]; hi2 = hi[:]
        for r in range(m):
            j, v = a[q + 1 + 2 * r], a[q + 2 + 2 * r]; o = hi[j] if v == lo[j] else lo[j]; lo2[j] = hi2[j] = o
        walk(q + 1 + 2 * m, lo2, hi2, False); return
    j = a[p + 1]; top.extend(a[p:p + 2])
    l0 = lo[:]; h0 = hi[:]; l0[j] = h0[j] = lo[j]; walk(p + 2, l0, h0, False)
    l1 = lo[:]; h1 = hi[:]; l1[j] = h1[j] = hi[j]; walk(ends[p + 2], l1, h1, False)
walk(0, lo, hi, True)
for n_, (p, q) in enumerate(pieces): open(f"{out}.c{n_}.ctree", "w").write(enc(a[p:q]))
open(f"{out}.top.ctree", "w").write(enc(top)); open(f"{out}.top.jobs", "w").write("\n".join(jobs) + "\n")
if i is None: os.replace(src, src + ".uncut")
print(f"cut {src}: {len(pieces)} pieces of at most ~{target:g} MB, top {len(top)*2.3/1e6:.1f} MB")
