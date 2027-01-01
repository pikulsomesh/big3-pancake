# The account of MIDDLE.md, section 3, in exact fractions. Numbers of points and weights are NOT divided by m here.
from fractions import Fraction as F
from math import isqrt
def su(x):                                  # rational upper bound for a square root
    x=F(x); d=10**12; return F(isqrt(x.numerator*d*d//x.denominator)+1,d)
class No(Exception): pass
def req(c,s):
    if not c: raise No(s)
def account(m,g,kap,Pnon,Lam,par,big=12,Lx=None):
    """g: sum of (points-2)+ over bags; kap: unusable lines at a point; Pnon: points in nonunit bags; Lam: weight lost at units.
    par=(w,C,rho,N0). big: size of a cluster. Returns dict of bounds, or raises No."""
    w,C,rho,N0=par; w=F(w); C=F(C); rho=F(rho); m=F(m); eta=F(kap)/m; keep=1-w; r1=rho-eta/(1-eta)
    req(r1>0 and keep>0,"signs")
    k2pts=2*(big+6)
    req(w*(1-eta-(N0+k2pts)/m)>=F(1,2),"A few points in B")
    qq=F(big*big)/m; req((1+rho)*qq<=F(1,3) and w*(2*(1-eta)-2*qq)>=(1+rho)*qq and w*2*(1-eta)>=1,"B k=2")
    # parts with p <= P1 points and k>=3 are not bad
    lead=(1+rho-2/C)/(2*m); mid=F(1,2)-1/C; con=F(g+4)/2
    disc=mid*mid-4*lead*con; req(disc>0,"C no gap"); s=su(disc)
    lo=(mid-s)/(2*lead)+F(1,1000); hi=(mid+s)/(2*lead); lo+=F(1); hi-=F(1)
    P1=int(lo)+1; x=max(big-6,0)
    def ok(p): k=max(3,-((2*x-p)//6)); return k-2>=(1+rho)*F(p*p)/(2*m)+F(p)/C
    # k>=(p-2x)/6. Between multiples it is enough to test the largest p for each k
    # for k>=4 the condition with k=(p-2x)/6 is concave in p, so the ends p=18+2x and p=P1 are enough
    p0=18+2*x; req(ok(min(p0,P1)),"D k=3")
    if P1>p0:
        lin=lambda p: F(p-2*x,6)-2-(1+rho)*F(p*p)/(2*m)-F(p)/C
        req(lin(p0)>=0 and lin(P1)>=0,"D")
    D0=C+64; unw=Lam+1
    for n in (F(N0),2*m/3): req(n*((2*m-n)/2-kap)/(2*m)>=D0,"E middle")
    req(4*m/9-unw>=D0 and 2*N0+big<2*m-10,"F middle")
    P2=hi; H=None; L=F(Lam); 
    for it in range(12):
        # number of bad parts
        G=F(0)
        for _ in range(50):
            h=int((Pnon+G)/P2)
            if Lx: L=min(F(Lam),Lx(h,P2,G))
            G2=g+2*(2*h+L-1)
            if G2<=G: break
            G=G2
        # largest value over smaller numbers of parts as well (L depends on h)
        if Lx: G=max(g+2*(2*i+min(F(Lam),Lx(i,P2,G))-1) for i in range(1,h+1))
        Dl=G/(1-2/C); q=1-4*Dl/m
        req(q>0,"G root"); r=(1+su(q)-F(1,10**6))/2*m
        req(P2>(1-su(q)+F(2,10**6))/2*m,"G lower root")
        if r<=P2 or h==H: P2=max(P2,r); break
        P2=r; H=h
    req(P2>=2*m/3,"H size of A")
    I=G*max(1/(1-2/C),1/keep,1/(2*r1))+L
    req(I<4*m/9,"I closure")
    W=2*m/3                                # known: W < 2m/3; then W(1-W/2m) <= 2I is used again and again
    for _ in range(30): W=min(W,F(int(1000*2*I/(1-W/(2*m)))+1,1000))
    err=I*max(F(4,3),1+F(2,3)/(1-W/(2*m)))
    P=Pnon+G; v=P+P/2+L+G/(2*r1)+W
    return dict(H=h,G=G,I=I,W=W,err=err,v=v,P2=P2,Lam=L)
def minq(f,lo,hi):                          # least value of a polynomial f of degree <= 2 on [lo,hi]
    c=f(F(0)); a=(f(F(1))+f(F(-1)))/2-c; b=f(F(1))-a-c; v=[f(lo),f(hi)]
    if a>0 and lo<-b/(2*a)<hi: v.append(f(-b/(2*a)))
    return min(v)
def four(m,B,par):
    """4-chain, no 3-chain. B*B boxes in the choice of the chain. Section 5."""
    w,C,rho,N0=par; w=F(w); C=F(C); rho=F(rho); m=F(m); kap=15; eta=kap/m; keep=1-w; r1=rho-eta/(1-eta); Lam=14+F(90,1)/m
    req(r1>0 and keep>0,"signs"); req(w*(1-eta-(N0+24)/m)>=F(1,2),"A"); qq=36/m
    req((1+rho)*qq<=F(1,3) and w*(2*(1-eta)-2*qq)>=(1+rho)*qq and w*2*(1-eta)>=1,"B")
    D0=C+64
    for n in (F(N0),2*m/3): req(n*((2*m-n)/2-kap)/(2*m)>=D0,"E")
    req(4*m/9-Lam-1>=D0 and 2*N0+12<2*m-10,"F")
    # bags have <= 3 points, two clusters <= 6: k>=max(3,(p-6)/3). Not bad if k-2>=(1+rho-2/C)p^2/2m+p/C
    # p<=15: k=3. For p>=15 the condition with k=(p-6)/3 is concave in p: true at p=15, so true up to the larger root
    ld=(1+rho-2/C)/(2*m); req(1>=ld*225+F(15)/C,"D"); bb=F(1,3)-1/C; P2=(bb+su(bb*bb-16*ld)-F(1,10**6))/(2*ld)-1; req(P2>m/5,"D")
    rmax=F(1,2)+F(3,2)/B+2/m; H=None; M=max(1/(1-2/C),1/r1)
    for it in range(8):
        e1=F(0)
        for _ in range(20):
            h=int((4+2*e1)*m/P2); C0=2*h+Lam-1; n=(12+2*C0)/m
            if n<=e1: break
            e1=n
        e2=(12+2*kap+4)/m; k0=(P2-6)/3/m-F(12)/m    # e-y >= K - clusters >= k0
        def G(e,y,l): return (4-2*e+y-e2)*(e-y-(1-keep)*l-(y+e1-2*keep*l)/(C-2)-(C0+2)/m)-M*(y+e1-2*keep*l)
        lm=lambda y:(y+e1)/(2*keep)
        def pos(lo,hi):
            for l in (lambda y:F(0),lm):
                # G is concave in e: only the ends of max(2y, y+k0) <= e <= 2 matter
                for e,a,b in ((lambda y:F(2),lo,hi),(lambda y:2*y,max(lo,k0),hi),(lambda y:y+k0,lo,min(hi,k0))):
                    if a<=b and minq(lambda y:G(e(y),y,l(y)),a,b)<=0: return False
            return True
        ys=F(1,1); lo=F(0); hi=rmax
        req(pos(F(1,5),rmax),"first pass")
        lo=F(0); hi=F(1,5)                        # least y* such that G>0 on [y*, rmax]
        for _ in range(18):
            mi=F(int((lo+hi)/2*10**8)+1,10**8)
            if pos(mi,rmax): hi=mi
            else: lo=mi
            if hi-lo<F(1,10**7): break
        ys=hi; Gm=ys+e1; Dl=Gm/(1-2/C); q=1-4*Dl; req(q>0,"root")
        req(P2/m>(1-su(q))/2+F(1,10**6),"lower root"); r=((1+su(q))/2-F(1,10**6))*m
        if h==H or r<=P2: break
        P2=r; H=h
    req(P2>=2*m/3,"size")
    I=Gm*m*max(1/(1-2/C),1/keep,1/(2*r1))+Lam; req(I<4*m/9,"closure"); W=2*m/3
    for _ in range(30): W=min(W,F(int(1000*2*I/(1-W/(2*m)))+1,1000))
    err=I*max(F(4,3),1+F(2,3)/(1-W/(2*m))); P=(4+2*e1)*m
    return dict(H=h,G=Gm*m,ystar=ys*m,I=I,W=W,err=err,v=P*F(3,2)+Lam+Gm*m/(2*r1)+W)
GRID=[(w,C,rho,N0) for w in (F(51,100),F(52,100),F(55,100),F(6,10),F(65,100),F(7,10),F(75,100),F(8,10)) for C in (45,60,100,200,1000) for rho in (F(1,5),F(3,10),F(4,10),F(1,2),F(6,10)) for N0 in (300,400,500,700,1000,2500)]
def best(f,key):
    b=None
    for par in GRID:
        try: r=f(par)
        except No: continue
        if b is None or r[key]<b[0][key]: b=(r,par)
    return b
def pure(m):
    Lx=lambda h,P2,G: 12-(h*P2-G-8)/m+F(1,10)
    return lambda par: account(m,4,11,6*m+8,12+F(12,m),par,4,Lx)
def mixp(m):                                # m prime, any pair value: g0 <= 3|P|+2|M|
    s=isqrt(m)+1; g0=3*s+2*(s+1)
    return lambda par: account(m,g0+4,g0+30,4*m+12,12+F(5*g0+264,2*m),par)
def mixx(m,x):                              # pair value x
    g0=2*(x-1); return lambda par: account(m,g0+4,g0+30,2*m+4*x+12,12+F(5*g0+264,2*m),par)
