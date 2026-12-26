# Section 4 of CYCLES.md: block inequality  m*(j-2 or j-1) + C >= (1/3)*sum t_i(pairs), for blocks with no part of size >= m
from fractions import Fraction as F
worst={}
for m in list(range(18,61))+[80,121,200]:
    for jp in range(0,7):
        for k in [0]+list(range(3,m)):          # one middle part of size k, or none
            j=jp+(k>0); kap=2*jp+k
            for z in range(0,2*m+4):
                n=z+j
                if n<3: continue
                gain=m*(j-(2 if n%2==0 else 1))
                Cu=max(2*m-kap,0)                 # some untouched single
                Ct=z*max(1,-(-(2*m+1-z-kap)//2))  # all singles touched
                C=0 if z==0 else min(Cu,Ct)
                t=min(2*m,z+kap-2)
                s=gain+C-F(jp*t,3)
                if s<worst.get(m,10**9): worst[m]=s
                assert s>=0,(m,jp,k,z,s)
    for k in range(3,m): assert m*(k-2)-F(k*(k-1),2)>=F(m*k,4)
    assert F(2*m,3)-3>=F(m,2)
print('block inequality holds; smallest margin',min(worst.values()))
