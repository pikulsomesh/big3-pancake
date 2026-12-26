# own computation of the table of Theorem E and of the case m=8,9,10 of Theorem A'
from fractions import Fraction as Q
from math import ceil
def lt(x): return ceil(x)-1           # largest integer < x
def shares(m,n):
    a=n//2;c=Q(a,m-n+a);best=None
    for j in range(80,-1,-1):
        s=Q(j,80)
        if all((1-s)*k-2>=(1-2*s+c)*min(Q(k,2),Q(k*(k-1),2*m)) for k in range(4,400)) and 1-2*s+c>=0: return c,s
def run(m,n,big=False):
    if big: c,s=Q(n,2*m-n),Q(2,5)
    else: c,s=shares(m,n)
    u=(1+c)/m; W=Q(0);D=None;arg=None
    def put(tp,k,opts):  # opts: list of (e,size); the prover picks the best
        nonlocal W,D,arg
        r=min(Q(e,z) for e,z in opts)
        if r>W: W=r;arg=(tp,k)
        i=max(Q(2*m*z-(e//2*2),2)/(z-1) for e,z in opts)
        if D is None or i<D: D=i
    def low(k,strong):
        L=k*(2*m+1-k)
        if strong: L=max(L,2*k*(m-(k-1)//2))
        return L
    for k in range(2,12*m+1):
        S=n*k
        if k%2 and k>=3:
            e=S+2*m-1
            for st in(0,1):
                if e>=low(k,st): put('i',k,[(e,k)])
            for T in range(0,k*(k-1)//2+1):      # iii: larger part
                if 2*s*T>=2*m: break
                e=S+lt(2*m-2*s*T)+2*T
                if e>=low(k,0): put('iii',k,[(e,k)])
            for sz,base,tot in((2,lt(2*m+2*(1+c)),4*m-2),(2,2*m-1,4*m),(3,2*m-1,6*m)):
                for x in range(0,min(sz*k,tot)+1):
                    if S+base+x>=low(k,0): put('iv',k,[(S+base+x,k),(S+base+tot-x,k+sz)])
        if k%2==0:
            if k>=4:
                e=S+4*m-1
                if e>=low(k,1): put('ii',k,[(e,k)])
            for x in range(0,min(2*k,4*m-2)+1):
                e=S+lt(2*(1+c))+x
                if e>=low(k,0): put('v',k,[(e,k),(S+lt(2*(1+c))+4*m-2-x,k+2)])
            for sz,base,tot in((4,lt(4*(1+c)),8*m-4),(4,lt(2*(1+c)),8*m-2),(5,lt(2*(1+c)),10*m-2)):
                for x in range(0,min(sz*k,tot)+1):
                    if S+base+x>=low(k,0): put('vi',k,[(S+base+x,k),(S+base+tot-x,k+sz)])
            for T in range(0,50):       # pair and a larger part, T triples of Q at the larger part
                if 2*s*T>=2*(1+c): break
                base=lt(2*(1+c)-2*s*T)+2*T
                for x in range(0,min(2*k,4*m-2)+1):
                    if S+base+x>=low(k,0): put('vi+',k,[(S+base+x,k),(S+base+4*m-2-x,k+2)])
    return c,s,W,D,arg
for m,n in((5,2),(5,3),(6,2),(6,3),(7,2),(7,3)):
    c,s,W,D,a=run(m,n); print(m,n,'c',c,'s',s,'K',float(W),'rho',D,a)
for m,n in((8,2),(9,2),(9,3),(10,2),(10,3)):
    c,s,W,D,a=run(m,n,True); print(m,n,float(W)-n,a)
