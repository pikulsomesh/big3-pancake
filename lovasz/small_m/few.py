# Numerical conditions of SMALL_M.md, part II (few short chains): m >= kappa*J, J >= 2.
# Usage: python3 few.py kappa mmax step
import sys
from math import sqrt
def check(m,J):
    bad=[]; x0=21*J; y0=19*J                      # neighbours in X0 ; in bags with >= 2 points
    if not m/2-1>37*J: bad.append('choice of hexagons')
    dl=m-x0-y0/2-3                                # usable hexagons at a clean point
    # parts with k=s+d bags, s single points, d bags with 2..4 points
    KK=0.0
    for k in range(3,121):
        for d in range(k+1):
            s=k-d
            q=min(s*(s-1)/2+4*s*d+8*d*(d-1), (m*s+min(y0*s,4*m*d))/2+2*y0*d)
            rem=k-2-q/dl
            if rem<=0: bad.append(('rem',s,d)); continue
            f=[];g=[]                             # each of the two bounds is monotone in q: take ends separately
            for qq in (q,0.0):
                re=k-2-qq/dl; T=m*s+4*m*d-2*qq; f.append(T/re); g.append(T+4*m*(1-re))
            KK=max(KK,min(max(f),max(g)))
    # k > 120, per bag, 2/k <= 1/60 ; directions s:d
    for s,d in ((1.,0.),(0.,1.),(1.,y0/(4*m))):
        q=(m*s+min(y0*s,4*m*d))/2+2*y0*d; re=(s+d)*(1-1/60)-q/dl
        if re<=0: bad.append(('rem large',s,d)); continue
        KK=max(KK,(m*s+4*m*d)/re)
    p2=16/dl                                      # what a part with two bags may lack
    K=max(KK, 16*m+4*m*2*p2, 8*m+4*m*(1+p2), 8*m+4*m*p2+KK*p2, 8*m)
    # small sets: least n1 with n(dl-n+1) >= K
    n1=next((n for n in range(1,int(dl/2)+1) if n*(dl-n+1)>=K),None)
    if n1 is None: return bad+['no n1'],None
    n2=dl/2+sqrt(max(0,dl*dl/4-K))-1              # up to here n(dl-n+1) >= K
    for b in range(2,n1+1):
        n=n1                                      # b bags, at most n1-1 points
        C=b*(1-(n-1+7)/dl)
        if b>=3 and C<1+p2: bad.append(('J=1',b))
        if b>=4 and b%2==0 and C<2: bad.append(('J=0',b))
        if C<2*p2: bad.append(('J=2',b))
        if b>12: break
    # large sets
    co=(2*K+2*x0*m+2*(4*m+24*J))/m
    def roots(N,dd):
        z=dd*co/(2*N)
        if z>=.25: return None
        w=sqrt(1-4*z); return N*(1-w)/2,N*(1+w)/2
    r1=roots(2*m+1,1.0); N2=1+4*m*(m-1)/J; r2=roots(N2,2.0)
    if r1 is None or r2 is None: return bad+['roots'],None
    if not r1[0]<n2: bad.append('n between')
    if not r2[0]<r1[1]: bad.append('step 1-2')
    if not 1.05*co<r1[1]: bad.append('D=1')
    if not 4.2*co<r2[1]: bad.append('D<=4')
    ph=r2[1]
    for i in range(1,400):
        c=i//2; d=sum(abs(j-c) for j in range(i+1))*5/(i+1)+2
        r=roots(N2*(i+1),d)
        if r is None or not (5*i+4)*1.05*co<r[1] or not r[0]<ph: bad.append(('path',i)); break
        ph=r[1]
    return bad,(K/m,n1,n2/m,co/m)
if __name__=='__main__':
    ka=float(sys.argv[1]); M=int(sys.argv[2]); st=int(sys.argv[3]); cnt=0; last=None
    m=int(2*ka)
    while m<=M:
        J=int(m//ka); b,info=check(m,J); cnt+=1
        if b: last=(m,J,b[:3],info); 
        if m in (int(2*ka),1000,10000) or m+st>M: print(m,J,b[:4],info)
        m+=st if m>2000 else 1
    print('kappa',ka,'tested',cnt,'last failure',last)
