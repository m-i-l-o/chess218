"""Convert text .tree to compact .ctree. usage: ctree.py in.tree out.ctree
Stream of naturals, each a little-endian 5-bit varint over chars chr(48..111):
char value v<32 ends the number, v>=32 continues. Layout:
 L: 0, cert | F: 1, cert, m, (j v)*m, child | S: 2, j, child0, child1
 cert: k, then per weight (gap*2 + [w==S]) [, w if w!=S], gap = row - prev_row - 1 (prev=-1)."""
import sys
S=10**6
toks=open(sys.argv[1]).read().split(); out=[]; i=0
def put(x):
    assert x>=0
    while x>=32: out.append(chr(48+32+(x&31))); x>>=5
    out.append(chr(48+x))
def cert():
    global i
    k=int(toks[i]); put(k); prev=-1
    for j in range(k):
        r=int(toks[i+1+2*j]); w=int(toks[i+2+2*j]); put((r-prev-1)*2+(w==S)); prev=r
        if w!=S: put(w)
    i+=1+2*k
while i<len(toks):
    t=toks[i]; i+=1
    if t=='L': put(0); cert()
    elif t=='F':
        put(1); cert(); m=int(toks[i]); put(m)
        for j in range(m): put(int(toks[i+1+2*j])); put(int(toks[i+2+2*j]))
        i+=1+2*m
    elif t=='S': put(2); put(int(toks[i])); i+=1
s=''.join(out)
open(sys.argv[2],'w').write('\n'.join(s[p:p+4096] for p in range(0,len(s),4096))+'\n')
