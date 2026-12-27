# own check of SMALL_M.md [P1]-[P4], exact; written from the text, m L ranges on the command line
import sys, itertools
from fractions import Fraction as F
from math import isqrt, floor, ceil
from functools import lru_cache
@lru_cache(None)
def table(L):
    n=2*L; own=('own',0,2)
    P=[('P',2*i,2) for i in range(L)]+[('U',2*i+1,3) for i in range(L)]+[('M',2*i,4) for i in range(L)]
    def c(p,q):
        d=abs(p[1]-q[1]); d=min(d,n-d); return d,(p[2]+q[2]+d)/2
    allowed=lambda p,q:(lambda d,k:d<=p[2]+q[2] and k>=5)(*c(p,q))
    close=lambda p,q:c(p,q)[1]<=min(L-1,8)
    good=lambda S:all(sum(close(p,q) for q in S if q!=p)<=1 for p in S)   # rule: close to at most one other
    def best(start,pool,wt):
        # level by level
        mx=0; level=[(tuple(start),[q for q in pool if all(allowed(q,s) for s in start)])]
        while level:
            nl=[]
            for S,ca in level:
                mx=max(mx,sum(wt(p) for p in S))
                for i,q in enumerate(ca):
                    T=S+(q,)
                    if good(T): nl.append((T,[r for r in ca[i+1:] if allowed(q,r)]))
            level=nl
        return mx
    C=[p for p in P if p[0]!='M'];M=[p for p in P if p[0]=='M']; w=lambda p:p[0]!='own'
    return tuple(best(s,q,w) for s in ([],[own]) for q in (C,M,P))
NM=400
EX=[0,0,1]
for n in range(3,3000):EX.append(min(EX[-1]+isqrt(n-1),n*EX[-1]//(n-2),isqrt(n*n*(n-1)//4)))
def run(m,L,NM=NM):
    kC,kM,kT,rC,rM,rT=table(min(L,14));u=m-1;th=F(u,m);err=[]
    def X(n): return 0 if n<2 else min(EX[n],max(n-1,(5*n-10)//3)) if n<L else EX[n]
    # P1
    om=F(0);oms=F(0)
    def Q(s,d,sp,lin=False):
        # real LP style bounds of the text
        A2=min(kM*s,2*u*d)
        if not sp:
            c=[F(m*s+A2,2)+rM*d]
            if not lin:c+=[F((s+d)*(s+d-1),2),X(s+2*d),X(s)+s*min(kM,d)+min(F(rM*d),F(d*(d-1),2))]
        else:
            c=[F(m*s+min(A2+kC*s,kT*s),2)+2*rT*d]
            if not lin:c+=[kC*s+2*rC*d+min(X(s+2*d),X(s)+s*min(kM,d)+min(F(rM*d),F(d*(d-1),2)))]
        return min(c)
    for sp in(0,1):
        for k in range(1 if sp else 3,121):
            for d in range(k+1):
                s=k-d;q=Q(s,d,sp);
                q=floor(q); rem=(k if sp else k-2)-F(q,u)
                if rem<=0: err.append(('P1',sp,s,d));continue
                T=m*s+2*u*d
                v=max(F(T,k if sp else k-2),(T-(1 if sp else 2)*q)/rem)
                om=max(om,v);oms=max(oms,v) if sp else oms
        c0=F(0) if sp else F(2,121)
        for s,d in((F(1),F(0)),(F(0),F(1)),(F(1),F(kM,2*u)),(F(1),F(kT-kC,2*u))):
            q=Q(s,d,sp,True);rem=(s+d)*(1-c0)-q/u
            if rem<=0: err.append(('P1big',sp,s,d));continue
            T=m*s+2*u*d
            v=max(T/((s+d)*(1-c0)),(T-(1 if sp else 2)*q)/rem);om=max(om,v);oms=max(oms,v) if sp else oms
    K=ceil(max(F(8*u),4*u+om/u,oms))
    mu=min(m-F(kC,4),u-F(rC,4)); f=lambda n:mu*n-F(3,2)*X(n)
    # P2: brute LP by greedy on (value, cap) lists
    def lp(items,tot):
        r=F(0)
        for v,c in sorted(items,reverse=True):
            t=min(F(c),F(tot));r+=v*t;tot-=t
        return r
    N=0
    for n in range(1,NM):
        ok=True
        if f(n)<K:
            for d in range(n//2+1):
                s=n-2*d;b=s+d;A2=s*min(kM,d);A3=min(rM*d,d*(d-1)//2)
                base=[(1+th,X(s)),(F(3,2),A2),(F(1),A3)]
                C=b*u-lp(base,X(n))
                if b>=3 and b%2 and C<u+1: ok=False
                if b%2==0:
                    if C<1 or C-4<2: ok=False
                    if b*u-lp(base+[(F(1),2*s),(F(1,2),2*d)],X(n+4))<1: ok=False
                    if b>=4:
                        # exact integer optimum over types SSS,SSp,Spp,ppp ; Spp uses 2 single-pair adjacencies
                        t=X(n)//2;bv=0
                        for a in range(min(t,X(s)//2)+1):
                            for q in range(min(t-a,X(s)-2*a,A2//2)+1):
                                r=min(t-a-q,(A2-2*q)//2,A3)
                                e=min(t-a-q-r,A3//2)
                                bv=max(bv,a*(1+2*th)+q*(F(3,2)+th)+2*r+F(3,2)*e)
                        if b*u-bv<2*u: ok=False
                if not ok:break
        if f(n)<=0: ok=False
        if n>=3 and f(n)<=2*u: ok=False
        if m>5 and n>=2*u-2 and f(n)<=4*u+2: ok=False
        if not ok:break
        N=n
    if 2*mu-F(3,2)+2*(u-2)<=2*u or 2*u-kC+2*(u-1)<=2*u: err.append('P4small')
    # P3
    J=(L-1)//2;co=(2*(K-1)+L*(2*m-3))/F(m)
    b=[1,2*m+1,4*m*m-2*m+1]
    while len(b)<=J:b.append(ceil(F(7,5)*(F(4*m,5)-1)*b[-1]))
    w=2*J+1
    def d2():return F(2*m+2*(b[2]-2*m-1),b[2])
    av=d2() if J==2 else F(J)
    cons=[(1,b[1],F(2*m,2*m+1)),(2,b[2],d2())]+[(r,b[r],F(r)) for r in range(3,J+1)]
    I=60
    cons+=[(w*i,b[J]*(i+1),F(w*sum(abs(j-i//2) for j in range(i+1)),i+1)+av) for i in range(1,I+1)]
    # integer sizes: size x excluded if x(1-x/N')>dd*co/2
    exc=lambda x,c:x<c[1] and x*(1-F(x,c[1]))>c[2]*co/2
    def ival(c):   # integer interval of excluded sizes
        Np=c[1];g=c[2]*co/2;mid=Np//2
        if not exc(mid,c):return None
        lo,hi=0,mid
        while hi-lo>1:
            z=(lo+hi)//2
            if exc(z,c):hi=z
            else:lo=z
        lo2,hi2=mid,Np
        while hi2-lo2>1:
            z=(lo2+hi2)//2
            if exc(z,c):lo2=z
            else:hi2=z
        return hi,lo2
    iv=[(c[0],ival(c)) for c in cons]
    S=0;arg=0
    for D in range(1,I*w+1):
        x=floor(D*co);go=True
        while go:
            go=False
            for r,t in iv:
                if t and r<=D and t[0]<=x<=t[1]:x=t[0]-1;go=True
        if x>S:S=x;arg=D
    # tail D>I w: b_J > (9/8) w co with margin
    if not b[J]*F(9,10)>F(9,8)*w*co+F(4*av*co,2*1)/10 or arg>I*w//2: err.append(('tail',arg))
    if S+4*L>=F(b[J],2):S+=2*L
    if N<S:
        a=F(2,3)*mu-F(2,3)*K/(N+1)
        c=floor(a)+2
        if a<=F(5,3):err.append(('P3a',N,S))
        else:
            for _ in range(J-1):c=floor(F(3,5)*a*c+2)+1
            if c<=S:err.append(('P3',N,S,c))
    return err,(K,float(om),float(oms),N,S)
if __name__=='__main__':
    for L in range(5,16):print(L,table(L))
    for m in range(int(sys.argv[1]),int(sys.argv[2])+1):
        bad=[]
        for L in range(5,int(sys.argv[3])+1):
            e,i=run(m,L)
            if e:bad.append(L);last=(L,e[:3])
            if L in(5,6,7,9,14,30,100):print(m,L,i,e[:2],flush=True)
        print('m',m,'fails',len(bad),bad[-3:],bad and last,flush=True)
