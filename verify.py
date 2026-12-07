"""Check that every finished tree file in DIR parses completely (catches files scrambled by two writers).
Prints bad files; with --delete removes them.  usage: python3 verify.py DIR [--delete]"""
import os, sys, re
from multiprocessing import Pool
sys.setrecursionlimit(1000000)
def check(path):
    try:
        acc = 0; sh = 0; a = []
        for ch in open(path).read():
            n = ord(ch)
            if 48 <= n < 112:
                v = n - 48
                if v < 32: a.append(acc + (v << sh)); acc = 0; sh = 0
                else: acc += (v - 32) << sh; sh += 5
            elif ch != "\n": return path, "stray character"
        if sh: return path, "cut off mid-number"
        holes = 0
        def cert(p):
            k = a[p]; q = p + 1
            for _ in range(k): q += 1 if a[q] % 2 else 2
            return q
        stack = [0]; p = 0; todo = 1
        while todo:
            todo -= 1; t = a[p]
            if t == 0: p = cert(p + 1)
            elif t == 1: q = cert(p + 1); m = a[q]; p = q + 1 + 2 * m; todo += 1
            elif t == 2: p += 2; todo += 2
            elif t == 3: p += 2; holes += 1
            else: return path, f"bad tag {t}"
        if p != len(a): return path, f"{len(a) - p} extra numbers at the end"
        if path.endswith(".top.ctree"):
            n = len(open(path[:-6] + ".jobs").read().rstrip("\n").split("\n"))
            if holes > n: return path, f"{holes} holes but {n} jobs"
        return path, None
    except IndexError: return path, "ends too early"
    except Exception as e: return path, repr(e)
if __name__ == "__main__":
    D = sys.argv[1]
    files = sorted(os.path.join(D, f) for f in os.listdir(D) if f.endswith(".ctree"))
    bad = [(p, r) for p, r in Pool(os.cpu_count()).imap_unordered(check, files, chunksize=4) if r]
    for p, r in bad: print("BAD", os.path.basename(p), r)
    print(f"checked {len(files)} files, {len(bad)} bad")
    if "--delete" in sys.argv:
        for p, _ in bad: os.remove(p)
