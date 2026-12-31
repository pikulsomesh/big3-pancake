# own check of the block step in Theorem M (no Y*), unit = 1 triple, everything times 4 where the charge 1/4 appears. All integer data of a part are kept: (k,q,e,l,T,t_Q,t').
import itertools,sys
from functools import lru_cache
m=5
def need(t,q,k):              # share of a part with k>=3
    return max(0,m-max(0,2*m-t,2*m-(m*k-q-t)))
low={}
def note(n,x,w):
    if n not in low or x<low[n][0]:low[n]=(x,w)
def Fp4(k,l,q):return 4*(m*(k-2)+l)-5*q
# shares of one part add up to at most F'
for k in range(3,46):
    for q in range(0,min(k*(k-1)//2,m*k//2)+1):
        R=m*k-2*q;sh=[need(t,q,k) for t in range(R+1)];b=[0]*(R+1)
        for t in range(1,R+1):
            b[t]=max(b[t-1],max(b[t-s]+sh[s] for s in range(1,min(t,4*m)+1)),sh[t])
        # t<=R-l: l=0 worst because F' grows by l and b is monotone
        note('sum of shares k=%s'%(k if k<7 else '7+'),Fp4(k,0,q)-4*b[R],(k,q))
# parts as seen from one block
pairs=set()
for q in(0,1):
    for T in range(3):
        for l in range(2*m+1):
            for t in range(2*m+1):
                o=2*m-2*q-T-l-t
                if o<0:continue
                burden4=max(0,5*q-4*l)/(1 if o==0 else 2)
                pairs.add((2,q,l,t,o,burden4))
big={(k,q,0,t,0,-4*need(t,q,k)) for k in range(3,12) for q in range(min(k*(k-1)//2,m*k//2)+1) for t in range(m*k-2*q+1)}
FX=lambda P:P[1]+P[2]+P[4] if P[0]==2 else m*P[0]-P[1]-P[3]    # bound for F(Y)+w : pairs exact, others 7k-q-t
for P in pairs|big:
    t=P[3];n='pair' if P[0]==2 else 'k>=3'
    note('j=1 n odd '+n,4*max(0,2*m-FX(P))-P[5],P)
    note('j=1 n even '+n,4*(-m+max(0,2*m-t,2*m-FX(P)))-P[5],P)
key=lambda P:(P[3],FX(P),P[5])
kp=sorted({key(P) for P in pairs});kb=sorted({key(P) for P in big})
for A,B,n in((kp,kp,'pair,pair'),(kp,kb,'pair,k>=3')):
    for t1,f1,b1 in A:
        if b1<=0:continue
        for t2,f2,b2 in B:
            if b1+b2<=0:continue
            C=max(0,2*m-t1-t2,2*m-f1-f2,2*m-f1-t2,2*m-f2-t1)
            note('j=2 n even '+n,4*C-b1-b2,((t1,f1,b1),(t2,f2,b2)))
for n,(x,w) in sorted(low.items()):print(n,'least surplus',x/4,w)
