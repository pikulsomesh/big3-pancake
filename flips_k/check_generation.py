"""Order of <r_n, r_{n-1}, r_k> for 2 <= k <= n-2, against the condition quoted in PROOF.md, section 1."""
from math import factorial
def order(gens,n):
    # Schreier-Sims (deterministic, small n)
    e=tuple(range(n)); mul=lambda a,b:tuple(b[i] for i in a)
    def inv(a):
        r=[0]*n
        for i,x in enumerate(a): r[x]=i
        return tuple(r)
    trans=[{i:e} for i in range(n)]; S=[[] for _ in range(n)]
    def sift(g):
        for i in range(n):
            if g[i] not in trans[i]: return i,g
            g=mul(g,inv(trans[i][g[i]]))
        return n,e
    def add(i,g):
        S[i].append(g); q=[(p,h) for p in list(trans[i]) for h in ([g])]
        while q:
            p,h=q.pop(); t=mul(trans[i][p],h); 
            if t[i] not in trans[i]:
                trans[i][t[i]]=t; q+=[(t[i],s) for j in range(i,n) for s in S[j]]
            else:
                j,r=sift(t)
                if j<n: 
                    for l in range(i+1,j+1): add(l,r) if l==j else None
    changed=True
    for g in gens:
        i,r=sift(g)
        if i<n:
            for l in range(i+1): add(l,r) if all(r[x]==x for x in range(l)) else None
    while changed:                             # close up until every Schreier generator sifts to 1
        changed=False
        for i in range(n):
            for p in list(trans[i]):
                for s in [s for j in range(i,n) for s in S[j]]:
                    j,r=sift(mul(trans[i][p],s))
                    if j<n:
                        for l in range(i,j+1): add(l,r)
                        changed=True
    o=1
    for t in trans:o*=len(t)
    return o
def cond(n,k): return (n%2==0 and k%2==0) or n%4==3 or (n%4==1 and k%4 in (2,3))
if __name__=="__main__":
    rev=lambda n,k:tuple(range(k))[::-1]+tuple(range(k,n))
    for n in range(4,12):
        for k in range(2,n-1):
            o=order([rev(n,n),rev(n,n-1),rev(n,k)],n)
            assert (o==factorial(n))==cond(n,k),(n,k,o)
    print("condition confirmed for n = 4 to 11 and all k")
