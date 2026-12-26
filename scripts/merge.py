import itertools, random, sys
def apply(p,k): return p[:k][::-1]+p[k:]
def relators(n,Lmax):
    fl=[n,n-1,n-2]; p0=tuple(range(n)); out=[]
    def rec(p,w):
        if len(w)>=4 and p==p0 and w[0]!=w[-1]: out.append(tuple(w))
        if len(w)==Lmax: return
        for g in range(3):
            if w and w[-1]==g: continue
            rec(apply(p,fl[g]),w+[g])
    rec(p0,[]); return out
def run(n,Lmax,seed=0):
    random.seed(seed)
    fl=[n,n-1,n-2]
    perms=list(itertools.permutations(range(n))); idx={p:i for i,p in enumerate(perms)}
    N=len(perms); nb=[[idx[apply(p,k)] for k in fl] for p in perms]
    words=[w for w in relators(n,Lmax) if len(w)%2==0]
    mflip=[0]*N
    par=list(range(N))
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for v in range(N):
        for g in (1,2):
            a,b=find(v),find(nb[v][g])
            if a!=b: par[a]=b
    comps=len({find(v) for v in range(N)})
    print('n',n,'N',N,'initial loops',comps,'#words',len(words))
    order=list(range(N))
    progress=True
    while progress and comps>1:
        progress=False
        random.shuffle(order)
        for v in order:
            for w in words:
                # walk
                verts=[v]; u=v; ok=True; Fedges=[]
                for i,g in enumerate(w):
                    isM=(mflip[u]==g)
                    if isM != (i%2==1) : ok=False;break
                    if not isM: Fedges.append((u,g))
                    u=nb[u][g]; verts.append(u)
                if not ok: continue
                vs=verts[:-1]
                if len(set(vs))!=len(vs): continue
                roots=[find(a) for a,g in Fedges]
                if len(set(roots))!=len(roots): continue
                for a,g in Fedges:
                    b=nb[a][g]; mflip[a]=g; mflip[b]=g
                r0=roots[0]
                for r in roots[1:]: par[find(r)]=find(r0)
                comps-=len(roots)-1; progress=True
                if comps==1: break
            if comps==1: break
    # verify
    start=0; prev=-1; u=0; cnt=0; seen=set()
    while True:
        seen.add(u); cnt+=1
        nxt=[nb[u][g] for g in range(3) if g!=mflip[u] and nb[u][g]!=prev]
        prev,u=u,nxt[0]
        if u==start: break
    print('final comps',comps,'cycle through 0 length',cnt,'Hamiltonian',cnt==N)
    return comps
for n in range(5,9):
    run(n, 2*n+2)
