# Independent evaluation of MIDDLE.md sections 4 and 5. Exact fractions (roots rounded to the bad side).
# Everything normalised by m; the number H of bad parts is run over ALL feasible values, not iterated from below.
from fractions import Fraction as F
from math import isqrt
import sys
D=10**40
def up(x):
    x=F(x); return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
def rnd(x): return F(int(x*10**40)+1,10**40)      # round up
def dn(x): return F(int(x*10**40)-1,10**40)
class Bad(Exception): pass
def need(c,s):
    if not c: raise Bad(s)
def basic(h,kap,big,lam,par):
    w,C,rho,N0=map(F,par); eta=kap*h; kl=1-w; rp=rho-eta/(1-eta)
    need(rp>0 and 0<kl<F(1,2) and C>=45,'par')
    k2=2*(big+6)
    need(w*(1-eta-(N0+k2)*h)>=F(1,2),'ii')
    qq=big*big*h
    need((1+rho)*qq<=F(1,3) and w*(2*(1-eta)-2*qq)>=(1+rho)*qq and 2*w*(1-eta)>=1,'k2')
    need(N0*(1-N0*h/2-eta)/2>=C+64,'iv small')          # smaller set n=N0
    need(F(1,3)*(F(2,3)-eta)>=(C+64)*h,'iv 2m/3')
    need(F(4,9)-lam-h>=(C+64)*h and (2*N0+big+10)*h<2,'iv big')
    return w,C,rho,N0,eta,kl,rp
def finish(h,Gam,Lam,Pn,kl,rp,C):
    I=Gam*max(1/(1-2/C),1/kl,1/(2*rp))+Lam
    need(I<F(4,9),'I'); W=F(2,3)
    for _ in range(60): W=min(W,rnd(2*I/(1-W/2)))
    err=I*max(F(4,3),1+F(2,3)/(1-W/2))
    return dict(I=I,W=W,err=err,v=F(3,2)*(Pn+Gam)+Lam+Gam/(2*rp)+W,Gam=Gam)
def sec4(h,g,kap,Pn,Lam,par,big,pure):
    """h=1/m; g,kap absolute; Pn,Lam absolute"""
    h=F(h); g=F(g); Lam=F(Lam); lam=Lam*h; pn=F(Pn)*h
    w,C,rho,N0,eta,kl,rp=basic(h,F(kap),big,lam,par)
    # not bad for p<=lower root; real p between lower and upper root impossible
    A=(1+rho-2/C)*h/2; B=F(1,2)-1/C; c=(g+4)/2; d=B*B-4*A*c; need(d>0,'gap'); s=up(d)
    lo=2*c/(B+s-F(2,D)); lo=rnd(lo); hi=(B+s-F(2,D))/(2*A)*h; hi=dn(hi)      # hi normalised
    x=max(big-6,0); p=0
    # exact test, integer by integer, of "p <= lower root => not bad"
    top=int(lo)+1
    if top<4000: tests=range(1,top+1)
    else:
        f=lambda p:F(p-2*x,6)-2-(1+rho)*F(p*p)*h/2-F(p)/C
        need(f(30)>=0 and f(top)>=0,'small'); tests=range(1,31)
    for p in tests:
        k=max(3,-((2*x-p)//6)); need(k-2>=(1+rho)*F(p*p)*h/2+F(p)/C,'small %d'%p)
    def gam(H,P2):                                   # largest s consistent with H bad parts
        if not pure: return (g+2*(2*H+Lam-1))*h, Lam
        # s<=g+2(2H+L-1), L<=min(Lam, 12+12h-(H P2 - (s+8)h))  (P2 normalised)
        a=(g+4*H-2)*h
        s1=a+2*lam
        s2=(a+2*(12+12*h-H*P2+8*h)*h)/(1-2*h)
        s=min(s1,s2); return s,min(Lam,12+12*h-H*P2+s+8*h)
    P2=hi
    for _ in range(40):
        feas=[(gam(H,P2)+(H,)) for H in range(1,int(20/P2)+2) if H*P2<=pn+gam(H,P2)[0]]
        need(feas,'none'); G=max(f[0] for f in feas)
        dd=1-4*G/(1-2/C); need(dd>0,'root'); r=up(dd)-F(1,D)
        need(P2>(1-r)/2+F(1,10**9),'lower'); n=dn((1+r)/2)
        if n<=P2+F(1,10**13): break
        P2=n
    need(P2>=F(2,3),'2/3')
    # Gamma and Lambda belong to the same H: take the worst H afterwards
    outs=[finish(h,f[0],f[1]*h,pn,kl,rp,C) for f in feas]
    o={k:max(q[k] for q in outs) for k in outs[0]}; o['H']=max(f[2] for f in feas); return o
def pure(h,par): h=F(h); return sec4(h,4,11,6/h+8,12+12*h,par,4,True)
def mix(h,g0,par,small):
    h=F(h); g0=F(g0)
    P=4/h+12 if not small else 2/h+2*g0+16
    return sec4(h,g0+4,g0+30,P,12+(5*g0+264)*h/2,par,12,False)
# ---- section 5 -----
def four(h,B,par,Ystar=None):
    h=F(h); w,C,rho,N0,eta,kl,rp=basic(h,F(15),6,(14+90*h)*h,par); Lam=14+90*h
    A=(1+rho-2/C)*h/2; b=F(1,3)-1/C; d=b*b-16*A; need(d>0,'gap')
    for p in range(1,16): need(1>=(1+rho)*F(p*p)*h/2+F(p)/C,'small')
    need(F(15-6,3)-2-(1+rho-2/C)*225*h/2-F(15)/C>=0,'15')
    P2=dn((b+up(d)-F(2,D))/(2*A)*h); M=max(1/(1-2/C),1/rp); rmax=F(1,2)+F(3,2)/B+2*h; e2=46*h
    out=None
    for rnds in range(4):
        fe=[H for H in range(1,60) if H*P2<=4+12*h+(12+2*(2*H+Lam-1))*h]
        H=max(fe); C0=2*H+Lam-1; e1=(12+2*C0)*h; k0=(P2-6*h)/3-12*h
        def GG(E,y,l): return (4-2*E+y-e2)*(E-y-w*l-(y+e1-2*kl*l)/(C-2)-(C0+2)*h)-M*(y+e1-2*kl*l)
        def pos(a,bb):          # GG>0 on y in [a,bb], all E, lambda ends
            for z in (0,1):
                L=lambda y:z*(y+e1)/(2*kl)
                for E,u,v in ((lambda y:F(2),a,bb),(lambda y:2*y,max(a,k0),bb),(lambda y:y+k0,a,min(bb,k0))):
                    if u>v: continue
                    f=lambda y:GG(E(y),y,L(y))
                    f0=f(F(0)); q=(f(F(1))+f(F(-1)))/2-f0; l=f(F(1))-f0-q
                    pts=[u,v]
                    if q!=0 and u<-l/(2*q)<v: pts.append(-l/(2*q))
                    if min(f(t) for t in pts)<=0: return False
            return True
        if Ystar is None:       # least Y, in units of points, to 1/100
            a,bb=46,int(F(1,5)/h)
            need(pos(F(1,5),rmax),'first pass')
            while bb-a>1:
                c=(a+bb)//2
                if pos(c*h,rmax): bb=c
                else: a=c
            Y=bb
        else: Y=Ystar; need(pos(Y*h,rmax),'Y*')
        G=Y*h+e1; dd=1-4*G/(1-2/C); need(dd>0,'root'); r=up(dd)-F(1,D); need(P2>(1-r)/2,'lower'); n=dn((1+r)/2)
        if n<=P2+F(1,10**12): break
        P2=n
    need(P2>=F(2,3),'2/3'); o=finish(h,G,Lam*h,4+2*e1-G,kl,rp,C); o['Y']=Y; o['H']=H; return o
def eps(h,r):               # |E| bound, points
    return r['err']/h/(1-F(231,76)*r['err'])
if __name__=='__main__':
    fl=lambda o,h:{k:(o[k] if k in('H','Y') else round(float(o[k]/h if k in('Gam','I','W','err') else o[k]),4)) for k in o}
    pA=(F(3,4),60,F(1,5),300); pB=(F(7,10),45,F(3,10),300); pG=(F(13,20),45,F(3,10),500); pD=(F(51,100),200,F(3,10),700)
    pC=(F(11,20),100,1,500); pF=(F(51,100),400,1,2500)
    def trend(name,ms,f,keys):
        prev=None; mono=True; first=None
        for m in ms:
            o=f(m)
            if first is None: first=o; print(name,m,fl(o,F(1,m)))
            for k in keys:
                if o[k]>first[k]: mono=False; print('  LARGER than at the least m:',k,m)
        print('  tested',len(ms),'values up to',max(ms),'least m worst:',mono,flush=True)
    import random; random.seed(7)
    def rang(m0,step,n): return list(range(m0,m0+step*n,step))+[int(m0*1.35**i)+random.randrange(50) for i in range(1,90)]
    K=('v','err','I')
    trend('pure',rang(1000,1,700),lambda m:pure(F(1,m),pA),K)
    trend('pure D',rang(90000,37,200),lambda m:pure(F(1,m),pD),K)
    trend('mixed prime',rang(2500,1,900),lambda m:mix(F(1,m),5*isqrt(m)+7,pB,False),K)
    trend('mixed m/60',rang(6000,7,300),lambda m:mix(F(1,m),2*(m//60-1),pG,True),K)
    worst=[0,0,0]
    for x in list(range(1,60))+[int(60*1.3**i) for i in range(70)]:
        m=3100*x+60000; o=mix(F(1,m),2*(x-1),pD,True); need(450*o['err']<=1 and o['v']<=F(31,10),'E %d'%x)
        worst=[max(worst[0],float(450*o['err'])),max(worst[1],float(o['v'])),max(worst[2],float(eps(F(1,m),o)/m))]
    print('mixed 3100x+60000: 450err/m^2, v/m, |E|/m <=',worst)
    trend('four',rang(7200,1,500),lambda m:four(F(1,m),6,pC),K)
    trend('four F',rang(330000,101,60),lambda m:four(F(1,m),12,pF),K)
    # absolute sizes in case F with one fixed Y for all m
    top=[0]*4; Y=0
    for m in rang(330000,1001,60):
        o=four(F(1,m),12,pF); Y=max(Y,o['Y']); e=eps(F(1,m),o); c1=(2*o['v']/3-4)*m; c2=c1+2*e+2
        need((m-1)*(m-c2-1)>2*m*max(F(m,8)+c2+4,8*c2),'final'); need(450*o['err']<=1,'450')
        top=[max(a,float(b)) for a,b in zip(top,(o['v']*m-6*m,e,c1,c2))]
    print('case F, Y =',Y,': v-6m, eps, c1, c2 <=',top)
    o=pure(F(1,90000),pD); print('pure D eps',float(eps(F(1,90000),o)),'x-1 margin',float(90000*F(1,9)-8),'X1',float(F(231,76)*o['err']*90000))
