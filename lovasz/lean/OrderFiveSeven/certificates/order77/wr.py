# writes Lean for a node: functions emit(i, node) -> text
from tf import *
from certs import parts
lb=lambda b:'true' if b else 'false'
wl_=lambda w:'['+', '.join(str('abc'.index(c)) for c in w)+']'
def gmin(R,tgt=None,mode='d',lims=(300,1000,3000,10000,30000,100000,300000)):
    for L in lims:
        try: return gen(7,7,R,tgt,mode,L)
        except AssertionError: pass
    return None
def prove(K,ws,big=False):    # which words are trivial
    for lim in(3000,30000,300000)+((3000000,) if big else ()):
        o=subprocess.run(['/tmp/o7/rel','7','7','PROVE',str(lim)],input=f"x|{';'.join(K)}|{';'.join(ws)}\n",capture_output=True,text=True,cwd='/tmp/o7').stdout.split('\n')
        r=[l.split('\t')[2].startswith('proved') for l in o if l.count('\t')>=2]
        if any(r): return r
    return [False]*len(ws)
ex_w=lambda x:'a'*x[0]+dw(x[1])+'a'
GC={}
def link(e,Q,K,N,cheap=0):
    a,ds,b,z=e; w=ex_w(a)
    for d in ds: w+=dw(d)+'a'
    c=[]
    for q in range(len(Q)) if z[1] else [None]:
        zz=[(0,z[0])]*(z[0]!=0)+([(q+1,z[1])] if q is not None else [])
        zw=''.join(((['abac']+Q)[k] if n>0 else (['abac']+Q)[k][::-1])*abs(n) for k,n in zz)
        for d in range(14):
            t=w+dw(d)+ex_w(b)[::-1]+zw[::-1]
            if len(t)%2==0: c.append((t,d,zz))
    p=prove(K,[x[0] for x in c],cheap<0); c=[x for x,y in zip(c,p) if y]; assert c,(e,Q)
    for L in(300,1000,3000) if cheap>0 else (300,1000,3000,10000,30000,100000,300000,1000000)+((3000000,) if cheap<0 else ()):
        o=[]
        for t,d,zz in c:
            try: o.append((gen(7,7,K,t,'e',L),d,zz))
            except AssertionError: pass
        if o: break
    else: assert 0
    g,d,zz=min(o,key=lambda x:len(x[0])); A,n,S,_=parts(g)
    fr=[]
    for m_ in mids(e):
        for f in range(14):
            v=m_+dw(f); v+='a'*(len(v)%2)
            if v not in N: fr.append(v)
    cs=[]
    for v in fr:
        x=gmin(K+rel(v),lims=(300,1000,3000)) if cheap>0 else gmin(K+rel(v),lims=(300,1000,3000,10000,30000,100000,300000)+((1000000,3000000) if cheap<0 else ())); assert x; cs.append(x)
    return f"(⟨{lb(a[0])}, {a[1]}, [{', '.join(map(str,ds))}], {lb(b[0])}, {b[1]}, {d}, ["+', '.join(f'({k}, {lb(n<0)}, {abs(n)})' for k,n in zz)+f"]⟩,\n  ⟨{A}, {n}, {S}⟩,\n  ["+',\n  '.join(cd(x) for x in cs)+'])'
LC={}
def lk(e,Q,K,N,cheap):
    k=(e,tuple(K),tuple(N))
    if k not in LC or (LC[k] is None and cheap<=0):
        try: LC[k]=link(e,Q,K,N,cheap)
        except AssertionError: LC[k]=None
    return LC[k]
def prune(E,H,Q,K,N):
    def ok(E):
        G=base(set(H)); [jo(G,e) for e in E]; return G.done()
    assert ok(E); C={}
    for cap,cheap in((0,1),(1,1),(0,0),(1,0),(2,0),(3,0),(0,-1),(1,-1),(2,-1)):
        if cheap<0: print('big',H[:3],cap,len(C),flush=True)
        F=[e for e in E if len(mids(e))<=cap and e not in C]
        for e,c in zip(F,EXE.map(lambda e:lk(e,Q,K,N,cheap),F)):
            if c: C[e]=len(c)
        if ok(list(C)): break
    F=sorted(C,key=lambda e:C[e]); U=[]; G=base(set(H))
    for e in F:
        if G.done(): break
        if jo(G,e): U.append(e)
    for e in sorted(U,key=lambda e:-C[e]):
        X=[x for x in U if x!=e]
        if ok(X): U=X
    return U
def route(H,L):
    E,f1,f2=steps(set(H)); nm=lambda t: t.split(' ')[0]+' '+lb(t.split(' ')[1]=='1')+' '+t.split(' ')[2]
    A=[(x,y,0,nm(t)) for x,y,t in E]+([((1,13),(1,2),-1,'.F1')] if f1 else [])+([((0,2),(0,11),1,'.F2')] if f2 else [])
    A+=[(e[0],e[2],e[3][0] if e[3][1]==0 else None,f'.L {k}') for k,e in enumerate(L)]
    bst=None
    for o in [(a,i) for a in(0,1) for i in range(2,14 if a else 12)]:
        P={(o,0):None}; q=[(o,0)]; end=None
        for st in q:
            if st[0]==o and abs(st[1])==1: end=st; break
            for x,y,v,t in A:
                if v is None: continue
                for p_,n_,dv,fw in((x,y,v,True),(y,x,-v,False)):
                    if st[0]==p_:
                        u=(n_,st[1]+dv)
                        if abs(u[1])<=14 and u not in P: P[u]=(st,t,fw); q.append(u)
        if end:
            W=[]
            while P[end]: W.append((P[end][1],P[end][2])); end=P[end][0]
            if bst is None or len(W)<len(bst[1]): bst=(o,W[::-1])
    assert bst
    o,W=bst; Rn={o}; S2=[]; go=True
    while go:
        go=False
        for x,y,v,t in A:
            if (x in Rn)!=(y in Rn): Rn|={x,y}; S2.append(t); go=True
    assert len(Rn)==22
    return o,W,S2
LIM=60000; BIG=False
def alt(S,V,N,i,lev):
    r=RL[i]; Q=[WD[j] for j in S]+V; K=rels(Q)+[r]
    E=[e for e in edg(Q,r,lev) if len(mids(e))<=1 and not [v for w in mids(e) for v in openE(w,K,N)]]
    def fl(H):
        G=base(set(H)); [jo(G,e) for e in E]; return G.done()
    if not fl(S): return None
    H=list(S)
    for j in Hall:
        if j not in H and fl(H+[j]): H.append(j)
    return ('conn',S,V,list(N),H,E,[(j,('excl',S+[j],V)) for j in Hall if j not in H])
class Em:
    def __init__(s,i,tag): s.i=i; s.dep=0; s.t=tag; s.n=0; s.out=[]
    def thm(s,S,V,N,body):
        nm=f'good77_{s.t}_{s.n}'; s.n+=1
        s.out.append(f"theorem {nm} : Good.{{u}} 16 [{', '.join(map(str,S))}] [{', '.join(map(wl_,V))}] [{', '.join(map(wl_,N))}] {s.i} :=\n  {body}\n"); return nm
    def go(s,n,N=[]):
        if n[0]=='excl':
            S,V=n[1],(n[2] if len(n)>2 else []); K=rels([WD[j] for j in S]+V)+[RL[s.i]]; c=gmin(K,lims=(300,1000,3000,10000))
            ms=s.out; c=cd(c) if c else None
            if c is None or len(c)>LIM:
                for lev in (0,1,2):
                    if s.dep>=2: break
                    m=alt(S,V,N,s.i,lev)
                    if m is None: continue
                    k0,n0=len(s.out),s.n; s.dep+=1
                    try: nm=s.go(m,N)
                    except AssertionError: nm=None
                    s.dep-=1
                    if nm and (c is None or sum(map(len,s.out[k0:]))<len(c)): return nm
                    del s.out[k0:]; s.n=n0
                    if lev==1 and c: break
            if c is None:
                assert s.dep==0 or BIG,('excl',S,V)
                c=gmin(K,lims=(30000,100000,300000,1000000,3000000)); assert c,('excl',S,V); c=cd(c)
            return s.thm(S,V,N,f'Good.excl ({c}) (by decide +kernel)')
        if n[0]=='case':
            _,v,a,b=n; S,V=s.sv(n); x=s.go(a,N); y=s.go(b,N+[v])
            return s.thm(S,V,N,f'Good.case {wl_(v)} {x} {y}')
        if len(n)==7: _,S,V,N2,H,E,J=n
        else: _,S,H,E,J=n; V=[]
        H=list(H); G0=lambda X: (lambda G:([jo(G,e) for e in E],G.done())[1])(base(set(X))); J1=[]
        for j,m in J:
            if m[0]=='excl' and G0(H+[j]): H.append(j)
            else: J1.append((j,m))
        J=J1
        Q=[WD[j] for j in S]+V; K=rels(Q)+[RL[s.i]]; E=prune(E,H,Q,K,N); pickle.dump((s.i,S,V,N,H,E,K),open(f'm/rt{s.i}.pkl','wb')); o,W,S2=route(H,E)
        D=[LC[e,tuple(K),tuple(N)] for e in E]
        js=[s.go(m,N) for j,m in J]
        t='(List.forall_mem_nil _)'
        for x in js[::-1]: t=f'(List.forall_mem_cons.2 ⟨{x}, {t}⟩)'
        return s.thm(S,V,N,f"Good.conn [{', '.join(map(str,H))}] [{', '.join(str(j) for j,_ in J)}] [\n  "+',\n  '.join(D)+f"]\n  ({lb(o[0])}, {o[1]}) [{', '.join(f'({t_}, {lb(f)})' for t_,f in W)}] [{', '.join(S2)}] (by decide +kernel) {t}")
    def sv(s,n):
        while n[0]=='case': n=n[3]
        return n[1],n[2]
EXE=ThreadPoolExecutor(4)
def wrap_(body): return "import OrderFiveSeven.Tree\n\n/-! |ac| = |bc| = 7: paths and certificates for one relation. Written by `certificates/tree77.py`. -/\n\nset_option maxRecDepth 100000\n\nnamespace OrderFiveSeven\n\nuniverse u\n\n"+'\n'.join(body)+"\nend OrderFiveSeven\n"
if __name__=='__main__':
    R=pickle.load(open('tb.pkl','rb')); t=time.time(); i=int(sys.argv[1]); x=R[i]; assert x[5]==0
    m=Em(i,str(i)); m.go(('conn',[],x[7],x[6],[])); s=wrap_(m.out); open(f'out/R{i}.lean','w').write(s); print(i,len(s),time.time()-t)
