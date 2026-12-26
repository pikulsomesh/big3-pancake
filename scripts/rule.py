import itertools, sys
def canon_br(seq):
    s=list(seq); L=len(s); best=None
    for t in (s, s[::-1]):
        for i in range(L):
            c=tuple(t[i:]+t[:i])
            if best is None or c<best: best=c
    return best
def coset_key(p):
    # (b,c)-coset of stack p: bottom element x, bracelet of top n-1
    return (p[-1], canon_br(p[:-1]))
def count_cycles(n,S):
    fl=[n,n-1,n-2]
    perms=list(itertools.permutations(range(1,n+1)))
    idx={p:i for i,p in enumerate(perms)}
    N=len(perms)
    def ap(p,k): return p[:k][::-1]+p[k:]
    nb=[[idx[ap(p,k)] for k in fl] for p in perms]
    m=[1 if coset_key(p) in S else 2 for p in perms]
    seen=[False]*N; cyc=0
    for s in range(N):
        if seen[s]: continue
        cyc+=1; prev=-1; u=s
        while True:
            seen[u]=True
            a,b=[nb[u][g] for g in range(3) if g!=m[u]]
            nx=a if a!=prev else b
            prev,u=u,nx
            if u==s: break
    return cyc
def bracelets(elems):
    out=set()
    for p in itertools.permutations(elems): out.add(canon_br(p))
    return sorted(out)
def gaps_insert(C,y):
    # all bracelets from inserting y in each gap of bracelet C (as cyclic seq)
    C=list(C); return [canon_br(C[:i+1]+[y]+C[i+1:]) for i in range(len(C))]
if __name__=='__main__':
    # brute force n=4
    n=4; allG=[(x,C) for x in range(1,n+1) for C in bracelets([e for e in range(1,n+1) if e!=x])]
    print('n=4 gluings',allG)
    for r in range(len(allG)+1):
        for sub in itertools.combinations(allG,r):
            c=count_cycles(4,set(sub))
            if c==1: print('S4 works:',sub)
