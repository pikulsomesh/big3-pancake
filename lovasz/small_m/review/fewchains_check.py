# own check of the inequalities of Theorem B (section 9.2), exact fractions except square roots avoided by testing integers
from fractions import Fraction as F
import sys
def run(m,J):
    bad=[];x0=21*J;y0=19*J
    if not(F(m,2)-1>37*J and m-4>37*J):bad.append('choice')
    de=m-x0-F(y0,2)-3;p2=16/de;om=F(0);mx=F(0)
    def ends(q,cap,T0):
        A=[];B=[]
        for qq in(F(0),q):
            r=cap-qq/de;T=T0-2*qq;A.append(T/r);B.append(T+4*m*(1-r))
        return max(A),max(B)
    for k in range(3,122):
        for d in range(k+1):
            s=k-d;q=min(F(s*(s-1),2)+4*s*d+8*d*(d-1),F(m*s+min(y0*s,4*m*d))/2+2*y0*d)
            if k-2-q/de<=0:bad.append(('rem',s,d));continue
            a,b=ends(q,F(k-2),F(m*s+4*m*d));om=max(om,min(a,b));mx=max(mx,a)
    for s,d in((F(1),F(0)),(F(0),F(1)),(F(1),F(y0)/(4*m))):
        q=(m*s+min(y0*s,4*m*d))/2+2*y0*d;c=(s+d)*(1-F(2,122))
        if c-q/de<=0:bad.append('remL');continue
        a=max((m*s+4*m*d)/c,(m*s+4*m*d-2*q)/(c-q/de));om=max(om,a);mx=max(mx,a)
    # corrected: the case j=2 needs the largest T/rem (mx), not the minimum version
    K=max(om,16*m+8*m*p2,12*m+4*m*p2,8*m+4*m*p2+mx*p2)
    slip=(8*m+4*m*p2+mx*p2)<=max(om,16*m+8*m*p2,12*m+4*m*p2)
    n1=next((n for n in range(1,m) if n*(de-n+1)>=K),None)
    if not n1:return bad+['n1'],0
    n2=n1
    while (n2+1)*(de-n2)>=K:n2+=1
    t=1-(n1+6)/de
    if 3*t<1+p2 or 4*t<2 or 2*t<2*p2:bad.append('small')
    co=(2*K+2*x0*m+8*m+48*J)/m
    ex=lambda n,N,dd:n<N and n*(1-F(n)/N)>dd*co/2
    # excluded sizes: chain of intervals must cover everything above n2 up to the bound from the diameter
    def rng(N,dd):
        N=F(N);mid=int(N/2)
        if not ex(mid,N,dd):return None
        lo,hi=0,mid
        while hi-lo>1:
            z=(lo+hi)//2;lo,hi=(lo,z) if ex(z,N,dd) else(z,hi)
        a,b=mid,int(N)+1
        while b-a>1:
            z=(a+b)//2;a,b=(z,b) if ex(z,N,dd) else(a,z)
        return hi,a
    r1=rng(2*m+1,F(1));N2=1+F(4*m*(m-1))/J;r2=rng(N2,F(2))
    if not r1 or not r2:return bad+['roots'],0
    if r1[0]>n2+1:bad.append('between')
    if r2[0]>r1[1]+1:bad.append('12')
    if F(21,20)*co>r1[1]:bad.append('D1')
    if F(21,20)*4*co>r2[1]:bad.append('D4')
    ph=r2[1]
    for i in range(1,60):
        r=rng(N2*(i+1),F(5*sum(abs(j-i//2) for j in range(i+1)),i+1)+2)
        if not r or F(21,20)*(5*i+4)*co>r[1] or r[0]>ph+1:bad.append(('path',i));break
        ph=r[1]
    # i -> infinity: N2 > (5*1.05+5/8)*co
    if not N2>6*co:bad.append('tail')
    return bad,(float(K/m),float(om/m),float(mx/m),slip,n1,n2,float(co/m))
if __name__=='__main__':
    print(run(200,F(2)));print(run(184,F(2)))
    b=0;c=0;sl=0
    for m in list(range(200,420,3))+[500,777,1000,3000,10000,60000]:
        for J in {F(m//100),F(m,100),F(2),F((2+m//100)//2)}:
            r=run(m,J);c+=1
            if r[0]:b+=1;print('BAD',m,J,r)
            if r[1] and not r[1][3]:sl+=1
    print('cases',c,'bad',b,'slip matters',sl)
