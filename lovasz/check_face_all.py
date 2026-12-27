# Exact check of every inequality marked [P] in FACE_ALL.md.   python3 check_face_all.py dmin dmax
import sys
from fractions import Fraction as Fr
from math import ceil,floor
half=Fr(1,2)
def phi(d):
    k0=-(-d//3); return min([i*(d-i+1) for i in range(k0,2*k0-1)]+[d*k0]),k0
def sk(n,om,k):
    """largest s with n(k-2)-om*q >= s*t for 0<=t<=nk, q=min(k(k-1)/2,(nk-t)/2); V at t=0 must be >0"""
    V=lambda t:n*(k-2)-om*min(Fr(k*(k-1),2),(n*k-t)/2)
    assert V(0)>0,(n,om,k)
    ts=n*k-k*(k-1); c=[V(n*k)/(n*k)]
    if ts>0:c.append(V(ts)/ts)
    return min(c)
def giant_ok(n,l,m,tmin,tmax,X,ph):
    """phi/2 - X - (1-t)(nl-m/t)/2 > 0 for all t in [tmin,tmax]:  nl*t+m/t > nl+m-ph+2X"""
    nl=n*l; rhs=nl+m-ph+2*X
    f=lambda t:nl*t+m/t
    if tmin*tmin*nl>=m: return f(tmin)>rhs
    if tmax*tmax*nl<=m: return f(tmax)>rhs
    return rhs<0 or 4*nl*m>rhs*rhs           # minimum 2 sqrt(nl m)
def small_ok(n,l,th,b,s,typ):
    """b<k0, exact lower bound of max(A,H) by multipliers"""
    om=2-th;J=Fr(b*(b-1),2)
    if typ=='L':
        A=n*(b-1)-(2*om-s)*J; H=-n+n*b-(1-th)*Fr(b*l,2)-(2-s)*J
        if max(A,H)>0:return True
        base=lambda lam,kap: lam*n*(b-1)+(1-lam)*(kap*n*b-n)
    else: base=lambda lam,kap: lam*n*b+(1-lam)*kap*n*b-om
    N=20
    for i in range(N,-1,-1):
        for j in range(N,-1,-1):
            lam=Fr(i,N);kap=Fr(j,N);e=lam*om+(1-lam)*kap
            pJ=max(e,2*e-s)
            v=base(lam,kap)-J*pJ-(1-lam)*max(0,kap-th)*Fr(b*l,2)
            if typ=='PL': v-=2*b*max(0,e-s,e-pJ/2)
            if v>0:return True
    return False
def smallc(n,l,th,c,h,need,s):
    """H for |U-B|=c, h points of U-B in ordinary parts of Q"""
    D=2*n+1-l-c
    if D<0: return False
    al=1-th/2; assert c-h<=2*l or True
    f=lambda t:(-need+min(1-t/2,s)*Fr(h)*D/2+(1-t/2)*(c-h)*D/2+t*l*D/2)
    return f(th)>0 and f(Fr(1))>0      # s fixed at its least value; f is concave in t (min of linear)
def regime(n,l,m,tmin,tmax,first,bad,tag):
    d=int(2*n);ph,k0=phi(d);om=2-tmin
    def B(ok,*w):
        if not ok: bad.append((tag,str(n),l)+w)
    B(tmin>=Fr(4)/(n-1),'theta>=4/(n-1)',float(tmin))
    if tmin<Fr(4)/(n-1): return
    # ordinary parts k>=3: V>0 (k>=n+1 by hand)
    K=int(n)+2; S={k:sk(n,om,k) for k in range(3,K+1)}; smin=min(list(S.values())+[om/2])
    B(all(x>0 for x in S.values()),'V>0')
    # j=0 : A for b<=n+1, H for b>n+1
    for b in range(3,int(n+1)+1):
        cQ=b-2 if b%2==0 else b-1
        B(n*cQ-om*Fr(b*(b-1),2)>0,'j0 A',b)
    g=lambda X:giant_ok(n,l,m,tmin,tmax,X,ph)
    B(g(2*n),'j0 giant')
    # j=1 N odd pair
    for b in range(2,int(4*n),2):
        if b<k0 or b<=n-2: B(n*b-om*(Fr(b*(b-1),2)+b+1)>0,'j1odd A',b)
    B(tmin*(Fr(ph,2)-n)-om>0,'j1odd H')
    # j=1 N even pair
    for b in range(3,int(n)+1,2): B(n*(b-1)-om*(Fr(b*(b-1),2)+b+1)>0,'j1evenP A',b)
    B(g(2*n+om),'j1evenP giant')
    # j=2 PP
    for b in range(2,int(4*n),2):
        if b<k0 or b<=n-1: B(n*b-om*(Fr(b*(b-1),2)+2*b+2)>0,'PP A',b)
    B(tmin*(Fr(ph,2)-2*n)-2*om>0,'PP H')
    # j=1 L, PL small b
    for b in range(3,k0,2): B(small_ok(n,l,tmin,b,smin,'L'),'L small',b)
    for b in range(2,k0,2): B(small_ok(n,l,tmin,b,smin,'PL'),'PL small',b)
    B(min(tmin,smin)*(Fr(ph,2)-n)-om>0,'PL H')
    # j=1 L b>=k0, |U-B|>=k0
    for k in list(range(3,K+1)):
        s=S[k]
        if g(n/s): continue
        ok=g(n+(1-s)*n*k/2)
        B(ok,'L giant',k,float(s))
        for c in range(k0,k0+k):
            loss=Fr(0)                       # delta(S+B+Y)>=r(2n+1-r), r=c-k<k0; same for B+Y if r=l+c-k<k0
            for r,w in ((c-k,1-tmin),(l+c-k,1+tmax)):   # weights (1-theta)(1-s)/8 and (1+theta)(1-s)/8
                if 0<=r<k0: loss+=max(0,ph-r*(2*n+1-r))*w*(1-s)/8
            if c>=k: B(smallc(n,l,tmin,c,k,n,s) or g(n+(1-s)*n*k/2+loss),'L giant, c',k,c)
    B(g(n/(om/2)),'L giant k>n+1')
    for c in (k0,k0+1):
        r=c-2; loss=max(0,ph-r*(2*n+1-r))*Fr(1,8)
        B(smallc(n,l,tmin,c,2,n+om,Fr(0)) or g(2*n+om+loss),'j1evenP giant, c',c)
    if first:   # |U-B|=c<k0 possible, b>=k0
        for c in range(0,k0):
            if True:
                B(smallc(n,l,tmin,c,0,2*n,Fr(0)),'j0 c',c)
                if c>=2: B(smallc(n,l,tmin,c,2,n+om,Fr(0)),'j1P c',c)
                if c>=2: B(smallc(n,l,tmin,c,2,om,Fr(0)),'j1oddP c',c)
                if c>=4: B(smallc(n,l,tmin,c,4,2*om,Fr(0)),'PP c',c)
                for k in range(3,c+1):
                    B(smallc(n,l,tmin,c,k,n,S[k]),'L c',c,k)
                    if c>=k+2: B(smallc(n,l,tmin,c,k+2,om,Fr(0)),'PL c',c,k)   # share of Y2 not used
def run(d,bad):
    n=Fr(d,2);ph,k0=phi(d)
    def B(ok,*w):
        if not ok: bad.append((str(n),)+w)
    B(9*ph>=2*d*d,'phi')
    for l in range(4,int(n)+1,2):
        pm=Fr(l*(l-1),2)
        if pm>=2*n: regime(n,l,2*n,2*n/pm,Fr(1),True,bad,'R0')
        regime(n,l,2*n,Fr(1),Fr(1),True,bad,'theta=1')
        bm=3                            # least odd b with b(2n+1-b-l)<2n
        while bm*(2*n+1-bm-l)>=2*n: bm+=2
        B(bm>=k0 and bm>n-2,'bmin',bm)
        # r0=2
        for a in range(1,k0):
            lhs=min(Fr(2*a*l),4*(n*l-ph)); sig=min(Fr(bm),2*n-l-a)
            B(lhs<a*(2*n+1-a)+2*sig,'r0=2',l,a)
        B(5*ph>4*n*l,'r0=2 a>=k0',l); B(3*(ph-2*n)>2*n*l-4*n,'r0>=3',l)
        # r0=1
        th1=None;mm=None
        for a in range(1,int(2*n)+2):   # a>=2n: same value of f
            f=max(Fr(min(a,bm)),Fr(0)); f=min(f,2*n-l)
            f=max(f,a*(2*n+1-a-l)*half)
            if l+a<k0: P=Fr(a*l,2)
            else: P=min(Fr(a*l,2),(n*l-Fr(ph,2)+f)/2)
            P=min(P,pm)
            if P<n+f: continue
            t=(n+f)/P
            B(bm-1>=k0,'c>=k0 in R1',l,bm)
            regime(n,l,n+f,t,Fr(1),False,bad,'R1 a=%d'%a)
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for d in range(lo,hi+1):
        bad=[];run(d,bad); print(d,len(bad),'failures',bad[:8],flush=True)
