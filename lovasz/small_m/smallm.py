# All numerical conditions of SMALL_M.md for given (m, L). Exact fractions.
# Usage: python3 smallm.py m1 m2 Lmax      for each m the least R such that every L with R < L <= Lmax passes
# check(m,L,True) prints: K, omega ('ratio'), omega*, N ('ns'), N+1, S0, growth bound |A_J0|
import sys
from fractions import Fraction as F
from math import isqrt, floor, ceil
from functools import lru_cache
import attach
NMAX=400
ex=[0,0,1]                                   # bound for girth >= 5 graphs
for n in range(3,NMAX+1):
    d=isqrt(n-1)                             # some vertex has degree <= sqrt(n-1)
    ex.append(min(ex[-1]+d, n*ex[-1]//(n-2), isqrt(n*n*(n-1))//2))
def X(n,L):                                  # bound for x(B), |B| = n
    if n<=1: return 0
    b=ex[n]
    if n<=L-1: b=min(b,max(n-1,(5*n-10)//3))
    return b
@lru_cache(None)
def att(L): return attach.run(min(L,14))
def check(m,L,verbose=False):
    A=att(L); u=m-1; kC,kM,kT,rC,rM,rT=[A[k] for k in ('kC','kM','kT','rC','rM','rT')]
    fail=[]; th=F(u,m)
    # (A) remainders of parts with k bags
    rsp=F(0); ratio=F(0)                               # max of T/(rem)
    def qmax(s,d,special):
        ss=X(s,L) if s<=NMAX else 10**9
        sM=min(kM*s,2*u*d); sC=min(kC*s,kT*s-sM) if special else 0
        a=F(m*s+sM+sC,2)+d*(2*rT if special else rM)
        b=min(ss+s*min(kM,d)+min(d*rM,d*(d-1)//2),X(s+2*d,L) if s+2*d<=NMAX else 10**9)
        if special: b+=kC*s+2*rC*d
        r=min(a,b)
        if not special: r=min(r,F((s+d)*(s+d-1),2),X(s+2*d,L) if s+2*d<=NMAX else 10**9)
        return floor(r)
    for k in range(1,61):
        for d in range(k+1):
            s=k-d
            for special in (False,True):
                if not special and k<=2: continue
                cap=k if special else k-2
                q=qmax(s,d,special)
                rem=cap-F(q,u)
                if rem<=0: fail.append(('rem',special,s,d,q)); continue
                T=m*s+2*u*d-(q if special else 2*q)
                # T/rem is monotone in q: test both ends
                ratio=max(ratio,T/rem,F(m*s+2*u*d,1)/cap)
                if special: rsp=max(rsp,T/rem,F(m*s+2*u*d,1)/cap)
    # k > 60: per bag, with 2/k <= 1/30
    for special in (False,True):
        c0=F(0) if special else F(2,60)
        for s0,d0 in [(F(1),F(0)),(F(0),F(1))]+[(F(1),F(mu,2*u)) for mu in (kT-kC,kM)]:
            sM=min(kM*s0,2*u*d0); sC=min(kC*s0,kT*s0-sM) if special else 0
            q=(m*s0+sM+sC)/2+d0*(2*rT if special else rM)
            rem=(s0+d0)*(1-c0)-q/u
            if rem<=0: fail.append(('rem large',special,s0,d0)); continue
            for qq in (q,F(0)):
                T=m*s0+2*u*d0-qq; ratio=max(ratio,T/((s0+d0)*(1-c0)-qq/u))
                if special: rsp=max(rsp,T/((s0+d0)*(1-c0)-qq/u))
    K=max(F(8*u),4*u+ratio/u,rsp)            # see section 5 of SMALL_M.md
    K=ceil(K)
    # (C) cr(B) >= f(n)
    mu0=min(F(m)-F(kC,4),u-F(rC,4),F(u))
    f=lambda n: mu0*n-F(3,2)*X(n,L)
    # (B) small sets
    N=NMAX-5; why=None
    for n in range(1,NMAX-4):
        if f(n)>=K: continue
        glob=fail; fail=[]
        for d in range(n//2+1):
            s=n-2*d; b=s+d
            pool=[(1+th,X(s,L)),(F(3,2),s*min(kM,d)),(1,min(d*rM,d*(d-1)//2))]
            def val(pool,tot):
                v=F(0)
                for w,c in pool:
                    t=min(c,tot); v+=w*t; tot-=t
                return v
            C=b*u-val(pool,X(n,L))
            C0=C
            if b>=4 and b%2==0:              # no big part: only hexagons inside B
                t=X(n,L)//2; bv=F(0)
                for a3 in range(min(t,X(s,L)//2)+1):
                    b3=min(t-a3,X(s,L)-2*a3,s*min(kM,d)//2)
                    c3=min(t-a3-b3,(s*min(kM,d)-2*b3)//1)
                    c3=max(c3,0); e3=t-a3-b3-c3
                    bv=max(bv,(1+2*th)*a3+(F(3,2)+th)*b3+2*c3+F(3,2)*e3)
                C0=b*u-bv
            odd=b%2==1
            if b>=3 and odd and C<u+1: fail.append(('J=1',s,d,C))
            if b>=4 and not odd and C0<2*u: fail.append(('J=0 even',s,d,C0))
            if b>=2 and not odd:
                if C<1: fail.append(('J=1 par0',s,d,C))
                if C-4<2: fail.append(('J=2 two pairs',s,d,C))
                C2=b*u-val(pool[:2]+[(1,2*s)]+pool[2:]+[(F(1,2),2*d)],X(n+4,L))
                if C2<1: fail.append(('J=2',s,d,C2))
        # (E) end
        if n>=3 and not f(n)>2*u: fail.append(('E3',n))
        if not f(n)>0: fail.append(('E0',n))
        if n>=2*u-2 and not f(n)>4*u+2 and m>5: fail.append(('E2',n))
        if n>=2*u-2 and not f(n)>4*u+2 and m==5:
            for n1 in range(max(n-4,2*u-4),n+1):
                sav=u-1+max(0,2*u-2-n1)
                if not u*n1-2>F(3,2)*X(n1+5,L)-sav+F(n1+max(0,n1-(2*u-4)),4): fail.append(('E2',n,n1))
        loc=fail; fail=glob
        if loc: N=n-1; why=loc[:3]; break
    nb=N+1; ns=N
    if not 2*u-kC+2*(m-2)>2*u: fail.append(('E1',))
    if not 2*mu0-F(3,2)+2*(m-3)>2*u: fail.append(('E2pts',))
    # (D) large sets
    J=(L-1)//2
    al=F(2,3)*mu0; be=F(2,3)*K
    best=None
    b=[1,2*m+1,4*m*m-2*m+1]
    while len(b)<=J: b.append(ceil(F(7,5)*(F(4*m,5)-1)*b[-1]))
    b=b[:J+1]
    def ball(R):
        return b[R] if R<=J else F(b[J]*(R+1),2*J+1)
    coef=(2*(K-1)+F(L*(4*m-6),2))/m
    # allowed sizes n (section 7): for a diameter D and i with (2J+1)i <= D take i+1 balls of radius J on a shortest path
    co=float(coef)*(1+1e-9); bJ=float(b[J]); w=2*J+1
    av=float(F(2*m+2*(b[2]-2*m-1),b[2])) if J==2 else float(J)
    def di(i): 
        c=i//2; return sum(abs(k-c) for k in range(i+1))*w/(i+1)+av
    cons=[]                                  # (radius needed, x-, x+)
    for r1,N,dd in [(1,2*m+1,2*m/(2*m+1)),(2,b[2],float(F(2*m+2*(b[2]-2*m-1),b[2])))]+[(r2,b[r2],r2) for r2 in range(3,J+1)]:
        cons.append((r1,float(N),dd))
    for i in range(1,121): cons.append((w*i,bJ*(i+1),di(i)))
    iv=[]
    for r1,N,dd in cons:
        disc=1-4*dd*co/(2*N)
        if disc>0: iv.append((r1,N*(1-disc**.5)/2,N*(1+disc**.5)/2))
    S=0; wit=None
    for D in range(1,120*w):
        n=D*co; ch=True
        while ch:
            ch=False
            for r1,lo,hi in iv:
                if r1<=D and lo<n<hi: n=lo; ch=True
        if n>S: S=n; wit=D
    if wit is not None and wit>60*w: fail.append(('S unbounded',wit))
    S=floor(S)+1                             # every allowed size is < S
    if S+4*L>F(b[J],2): S=S+2*L
    ok=nb>=S
    a1=al-be/nb
    c=floor(a1)+2 if a1>0 else 0
    if not ok:
        if a1>F(5,3):
            for j in range(1,J): c=floor(F(3,5)*a1*c+2)+1
        ok=c>=S and a1>F(5,3)
    if not ok: fail.append(('large',nb,c,float(S),wit,why))
    if verbose: print('m',m,'L',L,'K',K,'ratio',float(ratio),float(rsp),'ns',ns,'nb',nb,'S',float(S),'c',c,fail[:4],len(fail))
    return fail
if __name__=='__main__':
    LMAX=int(sys.argv[3]) if len(sys.argv)>3 else 120
    for m in range(int(sys.argv[1]),int(sys.argv[2])+1):
        bad=[L for L in range(5,LMAX+1) if check(m,L)]
        R=max(bad) if bad else 4
        print('m=%d: fails for L = %s ; R = %d'%(m,bad if len(bad)<14 else str(bad[:12])+'...',R),flush=True)
        if bad: print('    ',check(m,max(bad))[:4], ' L=5:',check(m,5)[:3])
