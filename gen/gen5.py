"""Certificate tree for the Lean-shaped model. usage: gen.py K T out [rulesfile]
Rules either from m240.py or from a file exported by Lean (one rule per line: k i1 a1 ... rhs)."""
import highspy, numpy as np, sys, collections, time, os
import m240
sys.setrecursionlimit(100000)
S=10**6
K,T,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
MODE=sys.argv[5] if len(sys.argv)>5 else "full"
if len(sys.argv)>4 and sys.argv[4]!="-":
    R=[]
    for line in open(sys.argv[4]):
        a=list(map(int,line.split())); k=a[0]
        R.append(("",[(a[1+2*i],a[2+2*i]) for i in range(k)],a[1+2*k]))
else:
    import os
    drop=tuple(os.environ.get("DROP","upper,nonneg").split(","))
    R=[x for x in m240.rules(K) if not x[0].startswith(drop)]
CAST=os.environ.get("CAST")=="1" or len(sys.argv)>4
n=m240.NV+(2 if CAST else 0); obj=m240.objective(); c=[obj.get(j,0) for j in range(n)]
if CAST:
    c[4805]=1; c[4806]=1
    if len(sys.argv)<=4: R=R+[("c1k",[(4805,1),(m240.pc(4,0),-1)],0),("c1r",[(4805,1),(m240.pc(7,2),-1)],0),
                           ("c2k",[(4806,1),(m240.pc(4,0),-1)],0),("c2r",[(4806,1),(m240.pc(0,2),-1)],0)]
LO=[0]*n; HI=[8 if 4736<=j<4741 else 1 for j in range(n)]
h=highspy.Highs(); h.setOptionValue("output_flag",False); h.setOptionValue("time_limit",1e9); h.setOptionValue("threads",1)
h.addVars(n,np.array(LO,float),np.array(HI,float)); h.changeColsCost(n,np.arange(n,dtype=np.int32),np.array(c,float))
for _,terms,rhs in R:
    h.addRow(-highspy.kHighsInf,rhs,len(terms),np.array([i for i,_ in terms],dtype=np.int32),np.array([a for _,a in terms],float))
h.changeObjectiveSense(highspy.ObjSense.kMaximize)
with open(out+".rows","w") as fo:
    fo.write(f"{n} {len(R)} {S} {(T+1)*S}\n"+" ".join(map(str,c))+"\n"+" ".join(map(str,LO))+"\n"+" ".join(map(str,HI))+"\n")
    for _,terms,rhs in R: fo.write(" ".join([str(len(terms))]+[f"{i} {a}" for i,a in terms]+["0","0","1",str(rhs)])+"\n")
pieces=[j for j in range(n) if j<384 or 4741<=j<4805]
LIM=(T+1)*S
def certify(dual,lo,hi):
    W=[]; rhs=0; col=collections.defaultdict(int)
    for k,d in enumerate(dual):
        wi=round(d*S)
        if wi<=0: continue
        W.append((k if len(sys.argv)>4 else 2*k,wi)); rhs+=wi*R[k][2]
        for i,a in R[k][1]: col[i]+=wi*a
    g=[c[j]*S-col.get(j,0) for j in range(n)]
    term=[max(g[j]*lo[j],g[j]*hi[j]) for j in range(n)]
    return rhs+sum(term),g,term,W
stats=collections.Counter()
def farkas(lo,hi):
    """An empty branch: scale the solver's infeasibility ray into leaf weights whose bound is below the limit."""
    ok,has,ray=h.getDualRay()
    if not has:
        h.setOptionValue("presolve","off"); h.run(); ok,has,ray=h.getDualRay(); h.setOptionValue("presolve","choose")
    assert has, "infeasible branch without a ray"
    for sgn in (-1,1):
        y=[max(0.0,sgn*v) for v in ray]
        lam=1e3
        while lam<1e12:
            b,g,term,W=certify([lam*v for v in y],lo,hi)
            if b<LIM: return W
            lam*=4
    raise AssertionError("could not certify infeasible branch")
OUT=open(out+".ctree.part","w"); BUF=[]; NCH=[0]
def put(x):
    assert x>=0
    while x>=32: BUF.append(chr(80+(x&31))); x>>=5
    BUF.append(chr(48+x))
    if len(BUF)>1<<16: flush()
def flush():
    s=''.join(BUF); BUF.clear(); out_s=[]
    for ch in s:
        out_s.append(ch); NCH[0]+=1
        if NCH[0]%4096==0: out_s.append('\n')
    OUT.write(''.join(out_s))
def putcert(W):
    put(len(W)); prev=-1
    for r,w in W:
        put((r-prev-1)*2+(w==S)); prev=r
        if w!=S: put(w)
IT=int(os.environ.get('SBIT','0')); BAS=os.environ.get('BAS')=='1'; ONE=os.environ.get('ONE')=='1'
def run(kind):
    t=time.time(); h.run(); stats[kind+'_t']+=time.time()-t; stats[kind+'_it']+=h.getInfo().simplex_iteration_count; stats[kind+'_n']+=1

JOBS=[]
DEPTH=int(sys.argv[6]) if MODE=="top" else (int(sys.argv[8]) if MODE=="subtop" else -1)
LEFTX=int(os.environ.get("LEFTX","0"))   # keep splitting this many extra levels down the all-left branch
def solve(lo,hi,d=0,left=True):
    if d==DEPTH+(LEFTX if left else 0) or (d>=DEPTH and not left and DEPTH>=0):
        ch=[(j,lo[j]) for j in range(n) if lo[j]==hi[j] and LO[j]!=HI[j]]
        put(3); put(len(JOBS)); JOBS.append(ch); return
    lo=lo[:]; hi=hi[:]; toks=[]
    while True:
        h.changeColsBounds(n,np.arange(n,dtype=np.int32),np.array(lo,float),np.array(hi,float)); run('main')
        if h.getModelStatus()==highspy.HighsModelStatus.kInfeasible:
            W=farkas(lo,hi); stats["certs"]+=1; stats["infeasible"]+=1; stats["leaves"]+=1; put(0); putcert(W); return
        assert h.getModelStatus()==highspy.HighsModelStatus.kOptimal, h.modelStatusToString(h.getModelStatus())
        b,g,term,W=certify(h.getSolution().row_dual,lo,hi); stats["certs"]+=1
        if b<LIM: stats["leaves"]+=1; put(0); putcert(W); return
        fx=[]
        for j in pieces:
            if lo[j]!=hi[j]:
                for v in (lo[j],hi[j]):
                    if b-term[j]+g[j]*v<LIM: fx.append((j,v)); break
        if fx:
            stats["fixes"]+=len(fx); put(1); putcert(W); put(len(fx))
            for j,v in fx: put(j); put(v)
            for j,v in fx: o=hi[j] if v==lo[j] else lo[j]; lo[j]=hi[j]=o
            continue
        x=h.getSolution().col_value
        fr=[(abs(x[j]-0.5),j) for j in pieces if lo[j]!=hi[j] and 1e-6<x[j]<1-1e-6]
        assert fr, f"stuck at whole-piece node, value {h.getInfo().objective_function_value}"
        SB=int(os.environ.get("SB","0"))
        if BAS: bs=h.getBasis()
        if SB>0 and len(fr)>1:
            cand=[j for _,j in sorted(fr)[:SB]]
            best=None
            for j in cand:
                vals=[]
                for v in (lo[j],hi[j]):
                    if BAS: h.setBasis(bs)
                    if ONE: h.changeColBounds(j,float(v),float(v))
                    else:
                        l2=lo[:]; h2=hi[:]; l2[j]=h2[j]=v
                        h.changeColsBounds(n,np.arange(n,dtype=np.int32),np.array(l2,float),np.array(h2,float))
                    if IT: h.setOptionValue('simplex_iteration_limit',IT)
                    run('sb')
                    if IT: h.setOptionValue('simplex_iteration_limit',2**31-1)
                    ok=h.getModelStatus() in (highspy.HighsModelStatus.kOptimal,highspy.HighsModelStatus.kIterationLimit)
                    vals.append(h.getInfo().objective_function_value if ok else -1e9)
                    if ONE: h.changeColBounds(j,float(lo[j]),float(hi[j]))
                score=max(0.0,b/S-vals[0])*max(0.0,b/S-vals[1])+1e-6*(2*b/S-vals[0]-vals[1])
                if best is None or score>best[0]: best=(score,j)
            j=best[1]
        else:
            j=min(fr)[1]
        stats["splits"]+=1
        l0,h0=lo[:],hi[:]; l0[j]=h0[j]=lo[j]
        l1,h1=lo[:],hi[:]; l1[j]=h1[j]=hi[j]
        put(2); put(j)
        if BAS: h.setBasis(bs)
        solve(l0,h0,d+1,left)
        if BAS: h.setBasis(bs)
        solve(l1,h1,d+1,False); return
t0=time.time()
h.changeColsBounds(n,np.arange(n,dtype=np.int32),np.array(LO,float),np.array(HI,float)); h.run()
print("root",round(h.getInfo().objective_function_value,2),flush=True)
if MODE in ("sub","subtop"):
    ch=open(sys.argv[6]).read().split("\n")[int(sys.argv[7])].split()
    L0=LO[:]; H0=HI[:]
    for a in range(0,len(ch),2): L0[int(ch[a])]=H0[int(ch[a])]=int(ch[a+1])
    h.changeColsBounds(n,np.arange(n,dtype=np.int32),np.array(L0,float),np.array(H0,float)); h.run()
    solve(L0,H0)
else: solve(LO,HI)
if MODE in ("top","subtop"): open(out+".jobs","w").write("\n".join(" ".join(f"{j} {v}" for j,v in c) for c in JOBS)+"\n")
flush(); OUT.write("\n"); OUT.close(); os.replace(out+".ctree.part",out+".ctree")
print({k:(round(v,1) if isinstance(v,float) else v) for k,v in stats.items()},f"{time.time()-t0:.0f}s")
