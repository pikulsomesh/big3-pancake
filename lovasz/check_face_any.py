"""Every numerical inequality used in FACE_ANY.md, exact fractions. n = d/2. usage: check_face_any.py dmin dmax. Prints failing (d,label)."""
from fractions import Fraction as Q
import sys
def run(d):
    bad=[]
    def ck(x,s):
        if not x: bad.append(s)
    n=Q(d,2); k0=-(-d//3); sg=Q(1,4)
    phi=min([i*(d-i+1) for i in range(k0,2*k0-1)]+[d*k0]); ck(9*phi>8*n*n,'phi')
    lam=int(n)
    # sec 3: parts of k>=3 points
    for k in range(3,2*d+20):
        q=min(Q(k*(k-1),2),n*k/2); f=n*(k-2)-sg*n*k-(1-2*sg)*q
        if k<=n-2: ck(f-q>=0,'part k=%d'%k)
        else: ck(f>=n*n/2-Q(9,4)*n-Q(3,2),'big part k=%d'%k)
    ck(n-2>=2,'free pair')
    # sec 4: j>=2 with weight
    ck(n-6>=0,'j>=3')
    for b in range(2,k0):
        A=Q(b)*(n+1-b)/2; P=Q(b*(b-1),2)
        if b>=3 and b%2: 
            ck(A>=n,'j0 odd b=%d'%b); ck(A-b>=n+2,'j1 pair even b=%d'%b)
            ck(max(A/4,A-Q(3,4)*P)>=n,'j1 larger b=%d'%b)
            ck(A>=n,'Y0 first b=%d'%b)
        if b%2==0:
            if b==4: ck(A>=2*n-6,'quad')
            elif b>=6: ck(A>=2*n,'j0 even b=%d'%b)
            ck(A-b>=2,'j1 pair odd'); ck(A-2*b>=4,'two pairs'); ck((A-b)/4>=2,'pair+larger')
            ck(A-2*b>=2,'Y0 second b=%d'%b)
    # large b, no Y0
    ck((3*phi-2*n*n)/6>=4*n+4,'K large')
    for c in range(12,k0): ck(Q(c)*(n+1-c)/2>=4*n+4,'K c=%d'%c)
    for c in range(1,12):
        ck(2*n-Q(c)*(n+1-c)/2+6*(c//3)<2*n,'near j0 c=%d'%c)
    ck(n+2+18<2*n,'near j>=1'); ck(12<k0 and 11<n-2,'near excl')
    # a quad with a single in two blocks
    ck((n/2-6)/2>=6,'quad beta2')
    x=lambda blsum: 6*int(blsum/(2*n-6))   # largest total lack of quads
    BL=n*(n-1)/2
    ck(x(BL)<2*n,'r=0 quads')
    ck(Q(7,4)*n+Q(3,2)<2*n-6,'big part excludes quads')
    F1=n; F2=2*n+2
    thr=n*n/2-Q(9,4)*n-Q(3,2)
    # r=1
    for c in range(3,k0): ck(Q(c)*(n+1-c)/2>=F1,'r1 first c=%d'%c)
    for c in range(5,k0): ck(Q(c)*(n+1-c)/2>=F2,'r1 second c=%d'%c)
    for F,L in((F1,n),(F2,Q(2))):
        bl=n*n-phi+2*F; ck(L+x(bl)<2*n,'r1 big rest'); ck(bl<=thr,'r1 no big part')
    ck(4<n-2,'')
    # r=2
    for Fs,L in((F1+F2,n+2),(2*F2,Q(4))):
        bl=n*n-phi+Fs; ck(L+x(bl)<2*n,'r2 mixed'); 
    ck(n*n-phi+2*F2<=thr,'r2 no big part')
    ck(3*phi>2*n*n+4*(2*n),'R large')
    for c in range(5,k0): ck(Q(c)*(n+1-c)/2>=2*n,'R c=%d'%c)
    ck(12<n-1,'R small')
    # r>=3
    ck(3*phi>2*n*n+6*F2,'r3')
    return bad
a,b=int(sys.argv[1]),int(sys.argv[2]); last=None
for d in range(a,b+1):
    r=run(d)
    if r: last=d; print(d,r[:6])
print('last failing d in range:',last)
