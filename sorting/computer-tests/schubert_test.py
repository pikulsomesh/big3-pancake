"""Compare sweeps with double Schubert polynomials.
Claim: w in S_n is a product of p left and q right sweeps without wasted swaps exactly when the
double Schubert polynomial of 1^m x w (m >= max(p,q)), with y -> -y and only x_1..x_p, y_1..y_q kept, is nonzero.
usage: schubert_test.py n p q"""
import sys, itertools
from collections import defaultdict
n,p,q=map(int,sys.argv[1:]); m=max(p,q); N=m+n
# polynomials: dict exponent tuple (x_1..x_N, y_1..y_q) -> coefficient
def mult(f,terms):
    h=defaultdict(int)
    for e,c in f.items():
        for v in terms:
            g=list(e); g[v]+=1; h[tuple(g)]+=c
    return dict(h)
f={(0,)*(N+q):1}
for i in range(1,N):
    for j in range(1,N-i+1): f=mult(f,[i-1,N+j-1] if j<=q else [i-1])
def dd(f,i):                      # divided difference in x_i, x_{i+1} (0-based i)
    h=defaultdict(int)
    for e,c in f.items():
        a,b=e[i],e[i+1]
        if a==b: continue
        lo,hi,s=(b,a,c) if a>b else (a,b,-c)
        for k in range(hi-lo):
            g=list(e); g[i]=hi-1-k; g[i+1]=lo+k; h[tuple(g)]+=s
    return {e:c for e,c in h.items() if c}
memo={tuple(range(N-1,-1,-1)):f}
def schub(w):
    if w in memo: return memo[w]
    i=next(i for i in range(N-1) if w[i]<w[i+1]); u=list(w); u[i],u[i+1]=u[i+1],u[i]
    memo[w]=dd(schub(tuple(u)),i); return memo[w]
def sweeps(pp,qq):
    ln=lambda w: sum(w[j]>w[i] for i in range(n) for j in range(i))
    S={tuple(range(n))}
    for left in [1]*pp+[0]*qq:
        T=set()
        for w in S:
            for mask in range(1<<(n-1)):
                I=[i for i in range(n-1) if mask>>i&1]; v=list(w)
                for i in (I[::-1] if left else I): v[i],v[i+1]=v[i+1],v[i]
                if ln(v)==ln(w)+len(I): T.add(tuple(v))
        S=T
    return S
def nonzero(w):
    F=schub(tuple(range(m))+tuple(m+a for a in w))
    return any(c and not any(e[p:N]) for e,c in F.items())
P=list(itertools.permutations(range(n))); NZ={w for w in P if nonzero(w)}; R=sweeps(p,q); Rs=sweeps(q,p)
print(f"n={n} left={p} right={q}: reachable {len(R)}, nonzero {len(NZ)}, sets equal: {R==NZ}; equal with left/right exchanged: {Rs==NZ}")
