# The numbers used in MIDDLE.md, with fixed parameters, in exact fractions.
from acct import *
import sys
def line(n,r): print(n,{k:(int(z) if k=='H' else round(float(z),1)) for k,z in r.items()},flush=True)
big=[1,2,5,10,100,10**4,10**8]
print("A. all 3-chains pure, closure only, m>=1000")
for m0 in (1000,1001,1003,1101,1500,2001,3001,5001,10**4+1,10**5+1,10**9+1):
    r=pure(m0)((F(75,100),60,F(1,5),300)); assert r['v']<=F(97,10)*m0; line(m0,r)
print("B. m prime, mixed chains, any pair value, m>=2500")
for m0 in (2500,2503,2600,2801,3001,3501,4001,5001,7001,10**4+1,10**5+1,10**7+1,10**10+1):
    r=mixp(m0)((F(70,100),45,F(3,10),300)); assert r['v']<F(m0*m0-1,4) and r['v']<=11*m0; line(m0,r)
print("C. 4-chain, no 3-chain, closure only, m>=7200 (6*6 boxes)")
for m0 in (7200,7201,7301,8001,10001,20001,10**5+1,10**7+1,10**10+1):
    r=four(m0,6,(F(55,100),100,F(1),500)); assert r['v']<=F(65,10)*m0; line(m0,r)
def F_ok(m,r): return 450*r['err']<=m
def eps(m,r): X=F(231,76)*r['err']; return r['err']*m/(m-X)      # bound for the number of points with F=-1
print("D. pure, any odd m >= 90000: integer function and orbit count")
for m0 in (90001,95001,10**5+1,10**6+1,10**9+1):
    r=pure(m0)((F(51,100),200,F(3,10),700)); e=eps(m0,r); v=r['v']; assert F_ok(m0,r)
    assert 2*v/m0-4<15 and 1-m0/(2*v/9+2*e)<=F(502,1000) and e*3649<6*m0-3*e; line(m0,r); print("   |E| <=",float(e))
print("E. mixed, pair value x, m >= 3100 x + 60000")
for x in (1,2,3,5,10,30,100,1000,10**4,10**6,10**9):
    m0=3100*x+60000; m0+=1-m0%2; r=mixx(m0,x)((F(51,100),200,F(3,10),700)); e=eps(m0,r); v=r['v']
    assert F_ok(m0,r) and v<F(36,10)*m0; line(m0,r)
print("F. 4-chain, no 3-chain, any odd m >= 330000 (12*12 boxes)")
for m0 in (330001,350001,10**6+1,10**9+1):
    r=four(m0,12,(F(51,100),400,F(1),2500)); e=eps(m0,r); assert F_ok(m0,r)
    c1=2*r['v']/3-4*m0+0; c2=c1+2*e+2          # |M| <= 2m + c1, section 7
    assert (m0-1)*(m0-c2-1)>2*m0*max(F(m0,8)+c2+4,8*c2); line(m0,r); print("   |E| <= %.1f, c1 <= %.1f, c2 <= %.1f"%(e,c1,c2))
print("G. mixed, pair value x <= m/60, m >= 6000, closure only")
for m0 in (6001,8001,10**4+1,10**5+1,10**9+1):
    r=mixx(m0,m0//60)((F(65,100),45,F(3,10),500)); assert r['v']<=11*m0; line(m0,r)
print("all ok")
