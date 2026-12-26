# Second, independent check of the graphs reported as NOCYCLE by all_small.cpp:
# (1) every perfect matching is listed and its complement is never one cycle;
# (2) a Hamilton path exists; (3) the graph is isomorphic to a known exception.
import sys, subprocess
sys.setrecursionlimit(10000)
def graph(n,edges):
    A=[set() for _ in range(n)]
    for u,v in edges: A[u].add(v); A[v].add(u)
    return A
def matchings(A):
    n=len(A); M=[-1]*n
    def rec():
        try: u=M.index(-1)
        except ValueError: yield M; return
        for v in A[u]:
            if M[v]<0:
                M[u]=v; M[v]=u; yield from rec(); M[u]=M[v]=-1
    yield from rec()
def single(A,M):
    p,v,k=-1,0,0
    while True:
        w=[x for x in A[v] if x!=M[v] and x!=p][0]; p,v=v,w; k+=1
        if v==0: return k==len(A)
def path(A):
    n=len(A); seen={0}
    def rec(v):
        if len(seen)==n: return True
        for w in sorted(A[v]-seen,key=lambda x:len(A[x]-seen)):
            seen.add(w)
            if rec(w): return True
            seen.remove(w)
        return False
    return rec(0)
def iso(A,B): # vertex 0 of A may go anywhere in B
    n=len(A); order=[0]
    for v in order: order+=[w for w in sorted(A[v]) if w not in order]
    def rec(i,f):
        if i==n: return True
        v=order[i]; back=[f[w] for w in A[v] if w in f]
        cand=set.intersection(*[B[x] for x in back])-set(f.values()) if back else set(range(n))
        for y in cand:
            if len(B[y]&set(f.values()))==len(back):
                f[v]=y
                if rec(i+1,f): return True
                del f[v]
        return False
    return len(A)==len(B) and rec(0,{})
known={}
for l in open('small.txt'):
    s=l.split(); e=list(map(int,s[2:]))
    if s[0] in('Petersen','Coxeter','T(Petersen)'): known[s[0]]=graph(int(s[1]),list(zip(e[::2],e[1::2])))
for l in sys.stdin:
    if not l.startswith('NOCYCLE n'): continue
    s=l.split(); n=int(s[1][2:]); A=graph(n,[tuple(map(int,x.split('-'))) for x in s[s.index('adj')+1:]])
    c=h=0
    for M in matchings(A): c+=1; h+=single(A,M)
    print(n,s[2],"perfect matchings",c,"with Hamiltonian complement",h,"Hamilton path",path(A),"isomorphic to",[k for k in known if iso(A,known[k])])
