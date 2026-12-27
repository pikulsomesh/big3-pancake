"""Exact checks for FACE_OVERLAP.md, Theorems 3 and 4 (n=d/2, units).  usage: check_face_overlap.py DMAX
Assumes: zeta(w)<=n-4 outside S;  F(W)>=TH*n for W, U-W both >= k0, TH=2.2."""
from fractions import Fraction as Q
import sys
DM=int(sys.argv[1]); TH=Q(11,5)
def k0(d): return -(-d//3)
def phi(d):
    k=k0(d); return min([i*(d-i+1) for i in range(k,2*k-1)]+[d*k])
sh=lambda j:Q(1,4) if j==3 else Q(2,5) if j==4 else Q(1,2)
def least(A,Tm,s): return A-(1-s)*Tm if Tm<=A else s*A      # min C+sT, C>=0, C+T>=A, 0<=T<=Tm
for d in range(40,DM+1):
    n=Q(d,2);k=k0(d);f=phi(d);al=lambda b:b*(n+1-b)/2
    assert 9*f>=2*d*d
    zm=n-4; rho=zm/(2*n-zm)
    assert n-4-2+2-2>=0                                       # pair in no block: g>=2n-2(zm/2)-2, value g-q-X
    for j in range(3,6*d):                                    # ordinary parts have no deficit
        s=sh(j);q=min(Q(j*(j-1),2),n*j/2)
        assert n*(j*(1-s)-2)-(1-2*s)*q-rho*q>=0,('part',d,j)
    assert 6+4*(zm/2)-2*n<=0                                  # 4-blocks
    for b in range(2,k):                                      # blocks, b<k0
        if b>=3: assert b==4 or al(b)>=(2*n if b%2==0 else n)
        if b==4: assert 4*n-6-4*(zm/2)>=2*n
        if b>=3 or b%2==0: assert b*(n-1-b)/2>=(n+2 if b%2 else 2)
        if b%2 and b>=3:
            for j in (3,4,5): assert least(al(b),min(Q(b*(b-1),2),Q(j*b,2)) if j<5 else Q(b*(b-1),2),sh(j))>=n,(d,b,j)
        if b%2==0:
            assert b*(n-3-b)/2>=4
            assert b*(n/2-b-1)>=2 or b*(n-1-b)/16>=2
    for c in range(5,k+4):                                    # blocks, small complement
        g=n+1-c
        if c<k: assert c*g/2>=2*n and c*g/4>=n
        if c<k+2: assert (c-2)*g/2>=n+2 and (c-2)*g/8>=2
        if c<k+4: assert (c-4)*g/2>=4
        for j in (3,4):
            if c<k+j:
                C=max(Q(0),(c-j)*g/2);T=max(Q(0),c*g/2-C); assert C+sh(j)*T>=n
    th=TH*n                                                   # both sides >= k0
    assert th>=2*n and th-n>=n+2 and th-2*n>=4 and th/2>=n and (th-n)/4>=2
    for j in (3,4): assert min(max(Q(0),th-t,th-j*n+t)+sh(j)*t for t in (Q(0),n*j/2,j*n,th,j*n-th) if 0<=t<=j*n)>=n,(d,j)
    for c in range(1,5): assert max(2*n-c*(n+1-c)/2,n+2 if c>=2 else 0,4)<2*n
    # kinds I, II are large:  I: b(n+5-b)<=2F<2n ; II: b(n+3-b)<2*3
    assert min(b for b in range(3,3*d,2) if b*(n+5-b)<2*n)>n-2
    assert min(b for b in range(2,3*d,2) if b*(n+3-b)<6)>n-2
    # Theorem 5: |S|=l<5n/3, r=r0+r1>=2 impossible
    for l in range(3,3*d):
        if 3*l>=5*n: break
        for r0 in range(0,12):
            for r1 in range(0,12):
                r=r0+r1
                if r<2: continue
                lo=min(n-1,2*n-l)
                deficit=r0*(n-lo)+3*r1
                if deficit>=2*n: assert r*f>2*((r0-2)*n+3*r1)+2*n*l,('kinds',d,l,r0,r1)
    # Theorem 5, Theta version
    l=(4*n/3-Q(33,5)); assert f/2-n*l/3>=TH*n
    # cover lemma
    lb=8*n/9-Q(22,5)
    assert (f-n*lb)/2>=TH*n
    assert max(x for x in range(1,k) if x*(2*n+1-lb-x)/2<TH*n)<=3
    assert (Q(2,3)*n)*(2*n-lb-5)/2>=TH*n
    # Theorem 2 of FACE_SMALL for odd l as well: see run of part2 with l=floor(d/2)
print('all hold for d = 40 ..',DM)
