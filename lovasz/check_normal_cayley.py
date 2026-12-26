# Check for NORMAL_CAYLEY.md: python3 check_normal_cayley.py NAME, with NAME one of the groups in G below.
# Heuristic search for a Hamilton cycle (random rotations); "not found" would not mean that none exists.
import itertools,random,sys,time
def gen(gs):
    n=len(gs[0]); e=tuple(range(n)); el={e}; fr=[e]
    while fr:
        nf=[]
        for x in fr:
            for g in gs:
                y=tuple(x[g[i]] for i in range(n))
                if y not in el: el.add(y); nf.append(y)
        fr=nf
    return sorted(el)
mul=lambda a,b:tuple(a[i] for i in b)
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def ham(adj,tl=4):
    n=len(adj); t=time.time()
    while time.time()-t<tl:   # Posa rotations
        P=[random.randrange(n)]; on={P[0]}; k=0
        while k<60*n:
            k+=1; u=P[-1]
            c=[v for v in adj[u] if v not in on]
            if c:
                v=min(c,key=lambda v:(sum(w not in on for w in adj[v]),random.random())); P.append(v); on.add(v); continue
            if len(P)==n and P[0] in adj[u]: return True
            v=random.choice(list(adj[u])); i=P.index(v); P[i+1:]=P[i+1:][::-1]
            if random.random()<.1: P.reverse()
    return False
def cyc(n,*cs):
    p=list(range(n))
    for c in cs:
        for a,b in zip(c,c[1:]+c[:1]): p[a]=b
    return tuple(p)
G={'S4':[cyc(4,[0,1]),cyc(4,[0,1,2,3])],'A4':[cyc(4,[0,1,2]),cyc(4,[1,2,3])],'D5':[cyc(5,[0,1,2,3,4]),cyc(5,[1,4],[2,3])],
'F20':[cyc(5,[0,1,2,3,4]),cyc(5,[1,2,4,3])],'F21':[cyc(7,[0,1,2,3,4,5,6]),cyc(7,[1,2,4],[3,6,5])],
'SL23':[cyc(8,[0,1,2,3],[4,5,6,7]),cyc(8,[0,4,2,6],[1,7,3,5]),cyc(8,[1,4,5],[3,6,7])],
'Q8':[cyc(8,[0,1,2,3],[4,5,6,7]),cyc(8,[0,4,2,6],[1,7,3,5])],
'S3xS3':[cyc(6,[0,1]),cyc(6,[0,1,2]),cyc(6,[3,4]),cyc(6,[3,4,5])],'A4xC2':[cyc(6,[0,1,2]),cyc(6,[1,2,3]),cyc(6,[4,5])],
'D6':[cyc(6,[0,1,2,3,4,5]),cyc(6,[1,5],[2,4])],'S5':[cyc(5,[0,1]),cyc(5,[0,1,2,3,4])],'A5':[cyc(5,[0,1,2]),cyc(5,[0,1,2,3,4])],
'PSL27':[cyc(7,[0,1,2,3,4,5,6]),cyc(7,[1,2],[3,6])]}
nm=sys.argv[1]; E=gen(G[nm]); ix={g:i for i,g in enumerate(E)}; e=E[[g==tuple(range(len(g))) for g in E].index(True)]
cl=set()
for g in E:
    if g!=e: cl.add(frozenset(x for h in E for x in (mul(mul(h,g),inv(h)),mul(mul(h,inv(g)),inv(h)))))
cl=list(cl); N=len(E); ok=bad=0
for r in range(1,len(cl)+1):
    for c in itertools.combinations(cl,r):
        S=set().union(*c)
        if len(S)*2>=N: continue   # Dirac
        if len(gen(list(S)))<N: continue
        adj=[set(ix[mul(g,s)] for s in S) for g in E]
        if ham(adj): ok+=1
        else: bad+=1; print('not found',nm,sorted(map(len,c)))
print(nm,'order',N,'classes',len(cl),'cycles found',ok,'not found',bad)
