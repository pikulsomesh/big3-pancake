# brute check: vertex-partition min-max formula on random small 3-uniform hypergraphs; icosahedron forest
import random,itertools
def parts(n):
    def rec(i,a,m):
        if i==n: yield tuple(a);return
        for c in range(m+1): yield from rec(i+1,a+[c],max(m,c+1))
    yield from rec(0,[],0)
def rank(lab,E):
    p=list(range(max(lab)+1)); r=0
    def f(x):
        while p[x]!=x:x=p[x]
        return x
    for e in E:
        for u,w in ((e[0],e[1]),(e[0],e[2])):
            a,b=f(lab[u]),f(lab[w])
            if a!=b:p[a]=b;r+=1
    return r
def nu(n,E):
    best=0
    def rec(i,S):
        nonlocal best
        if rank(range(n),S)<2*len(S):return
        best=max(best,len(S))
        for j in range(i,len(E)):rec(j+1,S+[E[j]])
    rec(0,[]);return best
def mn(n,E):
    best=99
    P=list(parts(len(E)))
    for lab in parts(n):
        p=max(lab)+1
        if n-p>=best: continue
        for q in P:
            g={}
            for e,c in zip(E,q):g.setdefault(c,[]).append(e)
            best=min(best,n-p+sum(rank(lab,x)//2 for x in g.values()))
    return best
random.seed(3);bad=0
for t in range(120):
    n=random.randint(4,6);T=list(itertools.combinations(range(n),3));E=random.sample(T,random.randint(2,min(5,len(T))))
    if nu(n,E)!=mn(n,E):bad+=1;print(n,E)
print('minmax bad',bad)
g=(1+5**.5)/2;V=[]
for a in(1,-1):
    for b in(g,-g):V+=[(0,a,b),(a,b,0),(b,0,a)]
adj=lambda i,j:abs(sum((x-y)**2 for x,y in zip(V[i],V[j]))-4)<1e-9
F=[t for t in itertools.combinations(range(12),3) if all(adj(*p) for p in itertools.combinations(t,2))]
print(len(F),next(S for S in itertools.combinations(F,5) if rank(range(12),S)==10))
