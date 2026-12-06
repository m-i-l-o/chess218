import sys,glob,os,time
S=10**6
def nums(path):
    acc=0;sh=0
    try: data=open(path).read()
    except FileNotFoundError: return
    for ch in data:
        n=ord(ch)
        if 48<=n<112:
            v=n-48
            if v<32: yield acc+(v<<sh); acc=0; sh=0
            else: acc+=(v-32)<<sh; sh+=5
for p in sorted(glob.glob(sys.argv[1] if len(sys.argv)>1 else os.path.expanduser("~/chess218/lean/Bound/data218/*.part"))):
    if not os.path.exists(p): continue
    it=nums(p); st=[]; leaves=certs=0; maxd=0
    def cert():
        k=next(it)
        for _ in range(k):
            x=next(it)
            if x%2==0: next(it)
    try:
        while True:
            t=next(it)
            if t==0:
                cert(); certs+=1; leaves+=1
                while st:
                    st[-1]+=1
                    if st[-1]==2: st.pop()
                    else: break
            elif t==1:
                cert(); certs+=1; m=next(it)
                for _ in range(2*m): next(it)
            elif t==2:
                next(it); st.append(0); maxd=max(maxd,len(st))
            elif t==3: next(it)
    except StopIteration: pass
    path="".join("R" if d else "L" for d in st[:12])
    age=(time.time()-os.path.getmtime(p))/60
    print(f"{os.path.basename(p)[:-11]:>10}  {leaves:>8} leaves  {os.path.getsize(p)/1e6:6.0f} MB  top of path: {path:<12}  (updated {age:.0f} min ago)")
