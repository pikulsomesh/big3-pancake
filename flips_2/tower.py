"""Builds the Hamilton cycles of PROOF.md for n = 10, 11, ... and checks the induction on the way.

  python3 tower.py 11     writes n10.txt, n11.txt (one stack per switched 8-cycle), to be checked by walk.c

Words are tuples. A window cycle H_w is given by its set T of switched squares (word, gap)."""
import sys
from bisect import bisect
from itertools import permutations
from math import factorial
from check_types import P,Q,R,M,canon
NAME={canon(P):'P',canon(Q):'Q',canon(R):'R'}

def par(v): return sum(v[j]>v[i] for i in range(len(v)) for j in range(i))&1
def sw(v,i):                                   # swap positions i, i+1 (counted from 1)
    v=list(v); v[i-1],v[i]=v[i],v[i-1]; return tuple(v)
def square(v,g): return min(v,sw(v,g-1),sw(v,g+1),sw(sw(v,g-1),g+1)),g      # gap g is between positions g, g+1
def ap(psi,v): return tuple(psi[x-1] for x in v)

class Window:                                  # w, T, J (list of sets), K, L (dict: first letter -> set)
    def walk(h):
        """follow H_w; it must be one cycle through all words and gaps. pos = order of the outer arcs"""
        w=h.w; v=tuple(range(1,w+1)); g=0; odd=0; start=(v,0); outer=[]; steps=0
        while 1:
            if g==0: outer.append(v)
            elif square(v,g) in h.T: v=sw(v,g-1) if odd else sw(v,g+1); odd^=1
            steps+=1
            if odd: g=0 if g==2 else (g-1 if g else w-2)
            else:   g=0 if g==w-2 else (g+1 if g else 2)
            if (v,g)==start: break
        assert steps==(w-2)*factorial(w)
        h.pos={v:i for i,v in enumerate(outer)}
    def type(h,S):
        ev=sorted((h.pos[S[i][s]],i,'RL'[par(S[i][s])]) for i in range(3) for s in (0,1))
        return canon([(i,m) for _,i,m in ev])
    def check(h):
        h.walk()
        sets=h.J+[h.K]+list(h.L.values())
        for A,B in permutations(sets,2):       # disjoint and unlinked
            a=sorted(h.pos[v] for x in A for v in x); b=[h.pos[v] for x in B for v in x]
            assert not set(a)&set(b) and len({bisect(a,y)%6 for y in b})==1
        for S in h.J:
            for i in range(3): assert S[i][1]==sw(S[i][0],h.w-2) and S[i][0]==z(S[i-1][0],0) and S[i][0][-1]==S[0][0][-1]
        for i in range(3): assert h.K[i][1]==sw(h.K[i][0],h.w-1) and h.K[i][0]==z(h.K[i-1][0],0)
        for f,S in h.L.items():
            for i in range(3): assert S[i][1]==sw(S[i][0],2) and S[i][0]==z(S[i-1][0],3) and S[i][0][0]==f
        j={NAME[h.type(S)] for S in h.J}; assert len(j)==1
        l={h.type(S) for S in h.L.values()}; assert l=={canon(M)}
        print(f"window {h.w}: one cycle through {factorial(h.w)} words; J type {j.pop()} for last letters",
              sorted(S[0][0][-1] for S in h.J),f"; K type {NAME[h.type(h.K)]}; L first letters",sorted(h.L),flush=True)

def z(v,i): return v[:i]+(v[i+1],v[i+2],v[i])+v[i+3:]     # the 3-cycle on positions i+1, i+2, i+3

def order(h,S,emb):
    """the six words of S in the order H_w meets them, embedded, even words moving right"""
    ev=[v for _,v in sorted((h.pos[v],v) for x in S for v in x)]; out=[emb(v) for v in ev]
    return out if par(out[0])==par(ev[0]) else out[::-1]
def glue(oA,oB,left,right):
    """switch three squares on two cyclic orders; left, right are the swaps on the two sides of the gap"""
    nxt={}
    for o in (oA,oB):
        for x,y in zip(o,o[1:]+o[:1]): nxt[x]=y
    assert len(nxt)==12 and all(sw(v,p) in nxt for v in nxt for p in (left,right))
    x=s=oA[0]; outer=[]; n=0
    while 1:
        if par(x): outer.append(x)
        x=sw(x,left) if par(x) else sw(x,right)
        if not par(x): outer.append(x)
        x=nxt[x]; n+=1
        if x==s: return outer if n==12 else None
def relabel(SB,targets):
    m={}
    for x,y in zip([v for x in SB for v in x],targets):
        for a,b in zip(x,y): assert m.setdefault(a,b)==b
    return tuple(m[i+1] for i in range(len(m)))
def matchings(SA): return [[SA[(j+k)%3][t^f] for j in range(3) for t in (0,1)] for k in range(3) for f in (0,1)]
last=lambda S:S[0][0][-1]
first=lambda S:S[0][0][0]

# ---- one more letter -------------------------------------------------------
def attach(h,psi,a,SA,SB):
    """cluster a (last letter a, relabelling psi) is joined through SA to cluster b through SB"""
    b=psi[last(SA)-1]; w=h.w; oA=order(h,SA,lambda v:ap(psi,v)+(a,))
    for m in matchings(SA):
        phi=relabel(SB,[ap(psi,v)[:-1]+(a,) for v in m])
        o=glue(oA,order(h,SB,lambda v:ap(phi,v)+(b,)),w-2,w)
        if o: yield b,phi,o
def new_K(o,SA,psi,a):
    pos={v:i for i,v in enumerate(o)}
    for t in (0,1):
        S=[(v,sw(v,len(v)-1)) for v in (ap(psi,SA[j][t])+(a,) for j in range(3))]
        if canon([(i,m) for _,i,m in sorted((pos[S[i][s]],i,'RL'[par(S[i][s])]) for i in range(3) for s in (0,1))]) in NAME: return S
def assemble(h,cl,joints,K):
    g=Window(); g.w=h.w+1; g.T={square(ap(psi,v)+(a,),gap) for a,psi in cl.items() for v,gap in h.T}
    g.T|={square(ap(psi,x[0])+(a,),h.w-1) for a,psi,SA in joints for x in SA}
    E=lambda S,a:[tuple(ap(cl[a],v)+(a,) for v in x) for x in S]
    g.J=[E(h.K,a) for a in cl]; g.K=K; g.L={}
    for a in cl:
        for S in h.L.values(): x=E(S,a); g.L.setdefault(first(x),x)
    return g
def grow(h):
    """w >= 7: join the clusters in the order 1, 2, ..., w+1"""
    J={last(S):S for S in h.J}; psi=tuple(range(2,h.w+2)); cl={1:psi}; joints=[]; K=entry=None
    for a in range(1,h.w+1):
        SA=J[psi.index(a+1)+1]; assert SA is not entry; entry=h.J[0]
        for b,phi,o in attach(h,psi,a,SA,entry):
            k=K or new_K(o,SA,psi,a)
            if k: break
        else: raise AssertionError
        K=k; joints.append((a,psi,SA)); cl[b]=psi=phi
    return assemble(h,cl,joints,K)
def grow_base(h):
    """w = 6, only two J-sets: search for an order of the 7 clusters that gives L-sets for all first letters"""
    def rec(cl,joints,a,psi,entry,K):
        if len(cl)==7: return (cl,joints,K) if K and len({q[f-1] for q in cl.values() for f in h.L})==7 else None
        for SA in h.J:
            if SA is entry or psi[last(SA)-1] in cl: continue
            for SB in h.J:
                for b,phi,o in attach(h,psi,a,SA,SB):
                    r=rec({**cl,b:phi},joints+[(a,psi,SA)],b,phi,SB,K or new_K(o,SA,psi,a))
                    if r: return r
    return assemble(h,*rec({7:tuple(range(1,7))},[],7,tuple(range(1,7)),None,None))

# ---- closing up: n = w + 3 -------------------------------------------------
def close(h):
    """a circle is n p W q with p < q; written as the word u = p W q of length N = n - 1"""
    N=h.w+2; n=N+1; J={last(S):S for S in h.J}; T=set(); psis={(1,N):tuple(range(2,N))}
    def link(old,new,SA,SB,side):
        psi=psis[old]; E=lambda c,f:lambda v:(c[0],)+ap(f,v)+(c[1],)
        s,left,right,gap=(N-1,N-3,N-1,N-2) if side=='end' else (1,1,3,2)
        for m in matchings(SA):
            phi=relabel(SB,[sw(E(old,psi)(v),s)[1:-1] for v in m])
            if glue(order(h,SA,E(old,psi)),order(h,SB,E(new,phi)),left,right):
                psis[new]=phi; T.update(square(E(old,psi)(x[0]),gap) for x in SA); return
        raise AssertionError
    enterL=None
    for p in range(1,N):
        enterJ=None
        for q in range(N,p+1,-1):                                  # {p,q} to {p,q-1}
            e=psis[p,q].index(q-1)+1; assert e!=enterJ
            link((p,q),(p,q-1),J[e],h.J[0],'end'); enterJ=last(h.J[0])
        if p+1<N:                                                  # {p,N} to {p+1,N}
            f=psis[p,N].index(p+1)+1; assert f!=enterL
            S=next(iter(h.L.values())); link((p,N),(p+1,N),h.L[f],S,'start'); enterL=first(S)
    assert len(psis)==N*(N-1)//2
    for (p,q),psi in psis.items(): T|={square((p,)+ap(psi,v)+(q,),g+1) for v,g in h.T}
    with open(f"n{n}.txt","w") as F:
        for u,g in T: F.write(' '.join(map(str,u[g:]+(n,)+u[:g]))+'\n')
    print(f"n = {n}: {len(T)} switched 8-cycles written",flush=True)

def load(fn):
    h=Window(); h.w=6; h.T=set(); h.J=[]; h.L={}; W=lambda s:tuple(map(int,s))
    for l in open(fn):
        l=l.split()
        if l[0]=='sq': h.T={square(W(v),int(g)) for v,g in (x.split(':') for x in l[1:])}; continue
        v=[W(x) for x in l[1:]]; S=[(v[2*i],v[2*i+1]) for i in range(3)]
        if l[0]=='J': h.J.append(S)
        elif l[0]=='K': h.K=S
        else: h.L[first(S)]=S
    return h
if __name__=="__main__":
    h=load("base6.txt"); h.check(); h=grow_base(h); h.check()
    top=int(sys.argv[1])
    while h.w+3<=top:
        close(h)
        if h.w+3<top: h=grow(h); h.check()
        else: break
