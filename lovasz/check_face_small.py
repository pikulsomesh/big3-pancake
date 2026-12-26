"""Exact checks (fractions) of the finite inequalities in NOTES.md.  n = d/2, everything in units.
Part 1: Theorem 1, d = 8..DMAX, all even l with 4 <= l <= d/2, p < d-1.   Part 2: Theorem 2, d = 40..DMAX.
Prints the first failing inequality for d < 40 in part 2 to show what stops the method."""
from fractions import Fraction as Q
import sys
DMAX=int(sys.argv[1]) if len(sys.argv)>1 else 400
def k0(d): return -(-d//3)
def phi(d):
    k=k0(d); return min([i*(d-i+1) for i in range(k,2*k-1)]+[d*k])
def part1(d,l):
    n=Q(d,2);k=k0(d);f=phi(d);P=2*n-1            # p < P
    assert 9*f>=2*d*d and f>2*n and 3*n-3>=2*n+1
    # sizes.  I: b>=3 odd, 2F>=b(2n+1-b-l), F<n
    I=[b for b in range(3,d+2) if b%2 and b*(d+1-b-l)<2*n]
    assert min(I)>=k,('I size',d,l)
    # II: b>=2 even, b(2n+1-b-l)<2b+2 ; set B' has b+2 points
    II=[b+2 for b in range(2,d+2) if b%2==0 and b*(d+1-b-l)<2*b+2]
    assert min(II)>=k,('II size',d,l)
    X=min(min(I),min(II))
    # r>=3: 3 phi <= 2nl+2n impossible
    assert 3*f>2*n*l+2*n
    # r=2, a>=k0 : 3 phi <= 4p+M <= 2nl+2p
    assert 3*f>=2*n*l+2*P
    # r=2, a=0 : sigma>0
    assert min(X,d-l)>0
    # r=2, 1<=a<k0
    for a in range(1,k):
        zR=min(Q(a*l),2*n*l-2*f)
        if zR<=0: continue
        sig=max(Q(0),min(Q(X),Q(d-l-a)))
        rhs=a*(2*n+1-a)+2*sig
        assert 2*zR<rhs or zR+2*P<=rhs,('r=2 small a',d,l,a)
    # one block of kind I: F(B)=F(R)<=p-n<n-1; sizes for which this is possible by degrees
    bs=[b for b in range(3,3*d) if b*(d+1-b-l)<2*n-2]
    as_=[a for a in range(1,3*d) if not(2*a*l<a*(2*n+1-a)+2*n or a*l+2*P<=a*(2*n+1-a)+2*n)]
    assert min(min(bs),min(as_),d-l)>=n-1,('r0=1',d,l)
D1=min(DMAX,200)
for d in range(8,D1+1):
    for l in range(4,d//2+1,2): part1(d,l)
print('part 1: all inequalities hold for d = 8 ..',D1,'and every even l from 4 to d/2')

def part2(d):
    n=Q(d,2);k=k0(d);f=phi(d);bad=[]
    def ck(c,name):
        if not c: bad.append(name)
    sh=lambda j:Q(1,4) if j==3 else Q(2,5) if j==4 else Q(1,2)
    l=(d//2)-(d//2)%2; pmax=Q(l*(l-1),2)
    th=f*Q(1,2)-n*l/3                              # Theta
    # ordinary parts
    big=[]
    for j in range(3,4*d):
        s=sh(j);q=min(Q(j*(j-1),2),n*j/2)
        v=n*(j*(1-s)-2)-(1-2*s)*q-min(q,pmax)
        if v<0:
            need=n*(Q(j)/2-2)                      # X > need
            big.append((j,need,-v))
    for (j,need,df) in big:
        ck(j>n-4 and j>=5,'part size %d has a deficit'%j); ck(2*need>=pmax,'two big parts')
        X=min(Q(j*(j-1),2),pmax,n*j/2)
        ck(X-need+3*(pmax-X)/n<=3*n/2,'D<=1.5n')
    ck(3*pmax/n<=3*n/2,'D4'); ck(n-4>=0,'pair in no block')
    al=lambda b:b*(n+1-b)/2
    def least(A,Tm,s): # min of C+sT, C>=0,C+T>=A,T<=Tm
        return A-(1-s)*Tm if Tm<=A else s*A
    # blocks without Y0, b<k0
    for b in range(2,k):
        if b>=3: ck(al(b)>=(2*n if b%2==0 else n) or b==4,'j=0 b=%d'%b)
        pr=b*(n-1-b)/2
        ck(pr>=(n+2 if b%2 else 2),'pair b=%d'%b)
        if b%2 and b>=3:
            for j in (3,4,5): ck(least(al(b),min(Q(b*(b-1),2),Q(j*b,2)) if j<5 else Q(b*(b-1),2),sh(j))>=n,'larger k=%d b=%d'%(j,b))
        if b%2==0:
            ck(b*(n-3-b)/2>=4,'two pairs b=%d'%b)
            ck(b*(n/2-b-1)>=2 or b*(n-1-b)/16>=2,'pair+larger b=%d'%b)
    # c=|U-B| with 5<=c<k0+4 : degree bounds from the other side; and c>=k0 (+size of part) : Theta
    for c in range(5,k+4):
        g=n+1-c
        if c<k: ck(c*g/2>=2*n,'j=0 c=%d'%c)
        if c<k+2: ck((c-2)*g/2>=n+2,'pair c=%d'%c)
        if c<k+4: ck((c-4)*g/2>=4,'two pairs c=%d'%c)
        for j in (3,4):
            if c<k+j:
                C=max(Q(0),(c-j)*g/2);T=max(Q(0),c*g/2-C); ck(C+sh(j)*T>=n,'k=%d c=%d'%(j,c))
        if c<k: ck(c*g/4>=n,'k>=5 c=%d'%c)
        if c<k+2: ck((c-2)*g/2/4>=2,'pair+larger c=%d'%c)
    ck(th>=2*n,'Theta j=0'); ck(th-n>=n+2,'Theta pair'); ck(th-2*n>=4,'Theta two pairs')
    for j in (3,4): ck(min(max(Q(0),th-t,th-j*n+t)+sh(j)*t for t in (Q(0),n*j/2,j*n,th,j*n-th) if 0<=t<=j*n)>=n,'Theta k=%d'%j)
    ck(th/2>=n,'Theta k>=5'); ck((th-n)/4>=2,'Theta pair+larger')
    # j>=3, j=2 odd
    ck(n-6>=0,'j>=3')
    # c<=4
    ck(max(3*n/2,n+1,n/2+9,Q(12),n+8)<2*n,'c<=4 total'); ck(k>5,'c<=4 unique')
    # blocks with Y0
    I=[b for b in range(3,d+2) if b%2 and b*(n+1-b)<2*n]; II=[b+2 for b in range(2,d+2) if b%2==0 and b*(n+1-b)<2*b+4]
    X=min(min(I),min(II)); ck(X>n-2 and X>=k and X>5,'sizes')
    ck(3*n/2<2*n-4,'r0=0'); ck(n-2>n/2+2 and n-4>=n/2+2,'r0=1')
    ck(n/2-6>=3,'bl large')
    ck(n-4>=k,'big part not in small R')
    for a in range(1,k): ck(a*(n-5-a)/2+min(Q(X),n-a)>0,'r=2 a=%d'%a)
    ck(3*f>6*n+2*n*l,'r=2 large'); ck(3*(f-2*n)>2*n*n-n,'r>=3')
    return bad
ok=[d for d in range(24,DMAX+1) if not part2(d)]
print('part 2 holds for d in',min(ok),'..',max(ok),'without exception:',ok==list(range(min(ok),DMAX+1)))
for d in range(28,40): print(d,part2(d)[:6])
