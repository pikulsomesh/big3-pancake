import itertools, collections, sys
def flips(n): return [n, n-1, n-2]
def apply(p,k): return p[:k][::-1]+p[k:]
def graph(n):
    perms=list(itertools.permutations(range(n)))
    idx={p:i for i,p in enumerate(perms)}
    nb=[[idx[apply(p,k)] for k in flips(n)] for p in perms]
    return perms,nb
def bfs(nb,s):
    d=[-1]*len(nb); d[s]=0; q=collections.deque([s])
    while q:
        u=q.popleft()
        for v in nb[u]:
            if d[v]<0: d[v]=d[u]+1; q.append(v)
    return d
def relators(n,L):
    # words (list of flip indices 0,1,2) of length L, no immediate repeat, returning to identity
    p0=tuple(range(n)); out=[]
    def rec(p,w):
        if len(w)==L:
            if p==p0: out.append(tuple(w))
            return
        for g in range(3):
            if w and w[-1]==g: continue
            rec(apply(p,flips(n)[g]),w+[g])
    rec(p0,[])
    return out
for n in range(4,9):
    perms,nb=graph(n)
    d=bfs(nb,0)
    girth=None
    for L in range(3,13):
        r=relators(n,L)
        if r: girth=L; break
    print(n,len(perms),'connected',min(d)>=0,'diam',max(d),'girth',girth,'#relators',len(r), r[:6])
