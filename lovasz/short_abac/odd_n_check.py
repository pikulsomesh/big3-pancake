# Control of every numerical inequality in SHORT_ABAC.md, exact fractions, n = 9, 11, ..., NMAX. Not needed for the proof.
from fractions import Fraction as F
import sys
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 61
def s(n,i): return F(i*(2*n+1-i),2)
def C(n,k): return min(s(n,i) for i in range(k,max(k,2*k-2)+1))      # also <= n*k
def cut(n,a,pa,o,po):
    """free triples leaving a set of weight a (pa heavy) with the rest of weight o (po heavy), pa+po=n. P on either side."""
    b=0
    for x,y,pp in ((a,o+1,pa),(a+1,o,po)):
        v=max([C(n,k) for k in range(1,min(x,y,2*n)+1)]+[s(n,z) for z in (x,y) if z<=2*n])
        b=max(b,v-pp)
    return b
def light(s0,p): return s0+p==2
def Q(s0,p): return 2*p*p-2*p+2*s0*p+F(s0*(s0-1),2)
def loss(n,s0,p):
    cap=2*n-F(n*s0,2)-p
    if 2*p>n: return max(F(0),cap)
    if light(s0,p): return F(p)
    return max(F(p),min(Q(s0,p)-n*(s0+p-2),cap))
def aa(n,s0,p): return max(F(0),2*n-F(n*s0,2)-p-loss(n,s0,p))
for n in range(9,NMAX+1,2):
    M=3*n; kap=F(n+3,n-1); K7=7*n-21
    assert C(n,7)==K7 and K7-F(n-1,2)>=4*n
    types=[(x,p) for p in range(n+1) for x in range(0,5) if x+p>=2]
    # losses
    for x,p in types:
        h=loss(n,x,p)
        if 2*p<n: assert h<=kap*p
        if 2*p<=n-3: assert h<=p
        if 2*p<n and x+p>2: assert h>=min(Q(x,p)-n*(x+p-2),2*n-F(n*x,2)-p)
    assert kap*n<2*n
    # all multisets with total loss >= 2n : exactly the three survivors
    surv=[]
    L=[(p,x,loss(n,x,p)) for x,p in types if p>0]
    p2=[t for t in L if 2*t[0]>n]
    for P,x,h in p2:
        for q,y,g in L:
            if q<=n-P and h+g+max(0,(n-P-q))>=2*n: surv.append((x,P,y,q,h+g-2*n))
    assert sorted(surv)==sorted([(0,(n+1)//2,0,(n-1)//2,1),(0,(n+1)//2,1,(n-1)//2,0),(0,(n+1)//2,2,(n-1)//2,0)]),surv
    small=lambda o,po: n*o-F(3,4)*o*(o-1)-F(po,2)
    # |O|=0, |B| even
    for al in range(4,M+1):
        for pS in range(0,min(n,al//2)+1):
            S=al-pS
            if S<4 or S%2: continue
            for o in range(max(0,2*n+1-al),M+1):
                pR=n-pS
                if o<2*pR or (al+o)%2==0: continue
                b=max(S*(n+1-al),cut(n,al,pS,o,pR)/2, small(o,pR) if o<=6 else 0)
                if b<2*n: assert o==0 or (o==2 and pR==0 and b>=2*n-F(3,2)),(n,al,pS,o,b)
    # blocks with one or two big parts, weight outside o>=n
    for al in range(2,M+1):
        for pS in range(0,min(n,al//2)+1):
            S=al-pS
            if S<2: continue
            A1=S*(n+1-al); A2=S*(n-3-al)
            for o in range(max(n,2*n+1-al),M+1):
                pW=n-pS
                if o<2*pW or (al+o)%2==0: continue
                cA=cut(n,al,pS,o,pW)
                if S%2==1:
                    assert A1>=n or al>=n-1
                    for x,p in types:
                        if p>pW or x+2*p>o or x+p<3: continue
                        a=aa(n,x,p)
                        if max(A1,cA/2-a)<n: assert n==9 and (x,p)==(0,3) and (pS>=2 or al>=8 and cA>=41),(n,al,pS,o,x,p)
                for x,p,q in ((0,2,4),(1,1,2),(2,0,1)):
                    if p>pW or x+2*p>o: continue
                    k=x+2*p; d=n*k-2*p; cY=cut(n,al+k,pS+p,o-k,pW-p)
                    for qq in range(q+1):
                        b=max(A1,(cA+cY-d+qq)/4)
                        need=(n if S%2 else 0)+max(0,qq-p)
                        if S%2==0 or S>=3: assert b>=need,(n,'light',al,pS,o,x,p,qq,b,need)
                        if S%2==0:
                            # second big part with >=3 vertices
                            for x2,p2_ in types:
                                if x2+p2_<3 or p2_>pW-p or x2+2*p2_>o-k: continue
                                b2=max(A2,(cA+cY-d+qq)/4-aa(n,x2,p2_))
                                if b2<max(0,qq-p): assert n==9 and (x2,p2_)==(0,3) and (x,p)==(0,2),(n,'two',al,o,x,p,qq,x2,p2_,b2)
                    if S%2==0:
                        for x2,p2_,q2 in ((0,2,4),(1,1,2),(2,0,1)):
                            if p2_>pW-p or x2+2*p2_>o-k: continue
                            k2=x2+2*p2_; r=o-k-k2; pR=pW-p-p2_; d2=n*k2-2*p2_
                            if r<2*pR: continue
                            cU=cut(n,al+k+k2,n-pR,r,pR)
                            b=max(A2,(cA+cU-d-d2+q+q2)/4,r*(n-F(k+k2,2))-F(3,4)*r*(r-1)-F(pR,2))
                            assert b>=max(0,q-p)+max(0,q2-p2_),(n,'2light',al,o,b)
    print(n,"ok",flush=True)
