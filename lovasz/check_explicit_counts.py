# EXPLICIT_LENGTH.md: the numerical inequalities of sections 3 and 4, exactly, for all odd m from 5 to 9999.
from fractions import Fraction as F
from math import ceil
for m in range(5,10000,2):
    q=F(8*(m-1)**2,m);lam=F(15*m-20,16);b2=4*m*m-3*m+1
    assert b2>=3*q and lam*b2>=5*q and lam**2*b2>=17*q
    n=1+(m+1)//2;j=0                      # |C_1|, found with relations of 2j+2 letters
    while n<=q:n=ceil(F(m,4)*n+2);j+=1
    assert 2*j+2<=12
    if m<12:print(f'm={m}: |B| <= {int(q)}, letters {2*j+2}')
print('ok')
