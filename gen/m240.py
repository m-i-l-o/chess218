"""Lean-shaped model for one Black-king square K (variable numbers match Lean).
 pc s k = s*6+k (k: 0 K,1 Q,2 R,3 B,4 N,5 P)   mv s t = 384+s*64+t   pm s j = 4480+s*4+j
 promo i = 4736+i (Q,R,N,Blight,Bdark)          b s = 4741+s (some Black piece other than the king on K)
Rules are (name, terms, rhs) meaning sum <= rhs."""
import itertools
f=lambda s:s%8; r=lambda s:s//8
NV=4805
def pc(s,k): return s*6+k
def mv(s,t): return 384+s*64+t
def pm(s,j): return 4480+s*4+j
def promo(i): return 4736+i
def bv(s): return 4741+s
def sgn(x): return (x>0)-(x<0)
def kinds(s,t):
    dx,dy=f(t)-f(s),r(t)-r(s)
    if s==t: return []
    out=[]
    if max(abs(dx),abs(dy))==1: out.append(0)
    if dx==0 or dy==0: out+= [1,2]
    elif abs(dx)==abs(dy): out+=[1,3]
    if {abs(dx),abs(dy)}=={1,2}: out.append(4)
    return out
def between(s,t):
    dx,dy=f(t)-f(s),r(t)-r(s)
    if not (dx==0 or dy==0 or abs(dx)==abs(dy)) or s==t: return []
    sx,sy=sgn(dx),sgn(dy); out=[]; x,y=f(s)+sx,r(s)+sy
    while (x,y)!=(f(t),r(t)): out.append(y*8+x); x+=sx; y+=sy
    return out
DIRS=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]
def ray(t,d):
    out=[];x,y=f(t)+d[0],r(t)+d[1]
    while 0<=x<8 and 0<=y<8: out.append(y*8+x); x+=d[0]; y+=d[1]
    return out
def light(s): return (f(s)+r(s))%2==1
def pmW(s,j):
    y,x=r(s),f(s)
    if y<1 or y>6: return 0
    w=4 if y==6 else 1
    return {0:w,1:1 if y==1 else 0,2:w if x>0 else 0,3:w if x<7 else 0}[j]
def objective():
    o={}
    for s in range(64):
        for t in range(64):
            if kinds(s,t): o[mv(s,t)]=1
        for j in range(4):
            if pmW(s,j): o[pm(s,j)]=pmW(s,j)
    return o
def occ(z): return [(pc(z,k),1) for k in range(6)]+[(bv(z),1)]
def rules(K):
    R=[]
    def add(name,terms,rhs): R.append((name,terms,rhs))
    # --- families from the 250 proof ---
    add("oneKing",[(pc(s,0),1) for s in range(64)],1)
    add("matQ",[(pc(s,1),1) for s in range(64)]+[(promo(0),-1)],1)
    add("matN",[(pc(s,4),1) for s in range(64)]+[(promo(2),-1)],2)
    add("matBl",[(pc(s,3),1) for s in range(64) if light(s)]+[(promo(3),-1)],1)
    add("matBd",[(pc(s,3),1) for s in range(64) if not light(s)]+[(promo(4),-1)],1)
    add("matSum",[(promo(i),1) for i in range(5)]+[(pc(s,5),1) for s in range(64)],8)
    add("units",[(pc(s,k),1) for s in range(64) for k in range(6)],16)
    for s in range(64):
        for t in range(64):
            ks=kinds(s,t)
            if ks: add(f"needPiece {s} {t}",[(mv(s,t),1)]+[(pc(s,k),-1) for k in ks],0)
            bt=between(s,t)
            if ks and bt: add(f"prefix {s} {t}",[(mv(s,t),1),(mv(s,bt[-1]),-1)],0)
        for j in range(4):
            if pmW(s,j): add(f"needPawn {s} {j}",[(pm(s,j),1),(pc(s,5),-1)],0)
    for t in range(64):
        for d,dd in enumerate(DIRS):
            q=ray(t,dd)
            if q: add(f"dirW {t} {d}",[(mv(s,t),1) for s in q]+[(pc(t,k),1) for k in range(6)],1)
    # --- new families ---
    for s in range(64):
        add(f"onePerSq {s}",occ(s), 0 if s==K else 1)
    for s in range(64):
        for t in range(64):
            if kinds(s,t):
                for z in between(s,t):
                    add(f"pathClear {s} {t} {z}",[(mv(s,t),1)]+([] if z==K else occ(z)), 0 if z==K else 1)
    for t in range(64):
        for d,dd in enumerate(DIRS):
            q=ray(t,dd)
            for m in range(len(q)-1):
                z=q[m]
                add(f"through {t} {d} {m}",[(mv(s,t),1) for s in q[m+1:]]+([] if z==K else occ(z)),0 if z==K else 1)
    for s in range(8,56):
        z=s+8
        if pmW(s,0): add(f"push {s}",[(pm(s,0),1)]+([] if z==K else occ(z)),0 if z==K else 1)
        if pmW(s,1):
            for z in (s+8,s+16): add(f"dbl {s} {z}",[(pm(s,1),1)]+([] if z==K else occ(z)),0 if z==K else 1)
        for j,dx in ((2,-1),(3,1)):
            if pmW(s,j):
                t=s+8+dx; tt=[(pm(s,j),1),(bv(t),-1)]
                if r(t)==5: tt.append((bv(t-8),-1))       # en passant: a Black pawn beside
                add(f"cap {s} {j}",tt,0)
    # Black king on K not attacked
    for s in range(64):
        if s==K: continue
        for k in kinds(s,K):
            bt=between(s,K)
            add(f"kingSafe {s} {k}",[(pc(s,k),1)]+[x for z in bt for x in occ(z)][:0] and [(pc(s,k),1)]+[(v,-1) for z in bt for v,_ in occ(z)],0)
        if r(K)>=1 and abs(f(s)-f(K))==1 and r(s)==r(K)-1: add(f"kingSafeP {s}",[(pc(s,5),1)],0)
    for v in range(NV):
        add(f"upper {v}",[(v,1)],8 if 4736<=v<4741 else 1)
        add(f"nonneg {v}",[(v,-1)],0)
    return R
