# Checks every numerical condition of SPARSE.md for given m (exact fractions). Usage: python3 consts.py [mmax]
import sys
from fractions import Fraction as F
from math import ceil
def ok(m):
    rho=F(1,m-1); bad=[]
    # section 5: parts with k bags (k=s+d), extra payment kappa
    if not 1-3*rho>=F(1,8)*6: bad.append('k=3')
    if not 2-6*rho>=F(1,8)*8: bad.append('k=4')
    for k in range(5,6*m):
        # worst over s (singles), d=k-s ; everything is linear in s in each branch, so test s=0..k
        for s in ((0,k) if k>60 else range(k+1)):
            d=k-s; q=min(F(k*(k-1),2),F(m*s,2)+9*k)
            if not k-2>=rho*q/2+F(m*s,4*(m-1))+F(d,2): bad.append('k=%d,s=%d'%(k,s))
    # k large: q<=ms/2+9k ; per bag
    if not 1-F(2,6*m)>=max(F(m,2*(m-1)),F(1,2))+F(9,2)*rho: bad.append('k large')
    # special part, per other bag (single / pair)
    if not 1>=max(F(m,2*(m-1))+F(9,2)*rho+3*rho, F(1,2)+F(9,2)*rho+F(9,2)*rho): bad.append('special')
    # section 6
    if not 3*(m-5)>=2*(m-1): bad.append('small A')
    # section 7
    need=16*m-8
    lo=[x for x in range(m-4,2*m-3) if x*(2*m-3-x)<need]
    tau=min(lo) if lo else 2*m-3        # every size m-4..tau-1 is excluded by (a)
    if tau<=m-4: bad.append('(a) m-4')
    delta=ceil((2*m-4-F(need,tau))/2)
    for r in range(2,40):
        if not delta*(delta-6)**(r-1)>r*(8*r+24) or delta<=7: bad.append('(b) r=%d'%r); break
        if not 2*m*(2*m-6)**(r-1)>=2*(2*r+1)*(8*r+24): bad.append('(c) r=%d'%r); break
    # section 8
    if not all(x*(2*m-3-x)>8*m for x in range(5,m-4)): bad.append('B<=4')
    if not m-1>7: bad.append('B empty')
    return bad,tau,delta
M=int(sys.argv[1]) if len(sys.argv)>1 else 120
for m in range(15,M+1):
    b,t,d=ok(m)
    if m<=32 or b: print(m,'tau',t,'delta',d,'fails:',b[:6])
print('checked up to',M)
