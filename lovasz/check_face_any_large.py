"""All inequalities of check_face_any.py for every real n >= 300 (d >= 600). Each is a polynomial in n (concave in b, c, so only end points matter);
phi is replaced by 8n^2/9. We expand in t = n - 300 and check that all coefficients are >= 0 and the constant one > 0."""
from fractions import Fraction as Q
class P:
    def __init__(s,c): s.c=[Q(x) for x in c]
    def __add__(s,o): o=o if isinstance(o,P) else P([o]); L=max(len(s.c),len(o.c)); return P([(s.c[i] if i<len(s.c) else 0)+(o.c[i] if i<len(o.c) else 0) for i in range(L)])
    __radd__=__add__
    def __neg__(s): return P([-x for x in s.c])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        o=o if isinstance(o,P) else P([o]); r=[Q(0)]*(len(s.c)+len(o.c)-1)
        for i,x in enumerate(s.c):
            for j,y in enumerate(o.c): r[i+j]+=x*y
        return P(r)
    __rmul__=__mul__
n=P([300,1]); phi=Q(8,9)*n*n; e=Q(2,3)*n; sg=Q(1,4)
A=lambda b:Q(1,2)*b*(n+1-b)
G={}
def f1(k): return n*(k-2)-sg*n*k-(1-sg)*k*(k-1)            # small parts, minus the hosted triples twice
G['part 3']=f1(P([3])); G['part n-2']=f1(n-2)
def f2(k,q): return n*(k-2)-sg*n*k-Q(1,2)*q
base=Q(1,2)*n*n-Q(9,4)*n-2                                   # slightly weaker than f >= n^2/2-9n/4-3/2 to have > 0 below
G['big n-2']=f2(n-2,Q(1,2)*(n-2)*(n-3))-base; G['big n+1']=f2(n+1,Q(1,2)*n*(n+1))-base
G['big slope']=Q(3,4)*n-Q(1,4)*n                            # k >= n+1 (q = nk/2): slope in k
for b,nm in((P([3]),'3'),(e,'end')):
    G['j0 odd '+nm]=A(b)-n; G['pair even '+nm]=A(b)-b-n-2
G['larger b<=12, 3']=A(P([3]))-Q(3,4)*3-n; G['larger 12']=A(P([12]))-Q(3,4)*66-n
G['larger A/4, 12']=A(P([12]))-4*n; G['larger A/4, end']=A(e)-4*n
for b,nm in((P([6]),'6'),(e,'end')): G['j0 even '+nm]=A(b)-2*n
for b,nm in((P([2]),'2'),(e,'end')): G['two pairs '+nm]=A(b)-2*b-4; G['pair+larger '+nm]=A(b)-b-8
G['K large']=(3*phi-2*n*n)*Q(1,6)-4*n-4
for c,nm in((P([12]),'12'),(e+1,'end')): G['K '+nm]=A(c)-4*n-4
G['near 1']=A(P([1]))-0
for c in range(1,12): G['near j0 %d'%c]=A(P([c]))-6*(c//3)
G['near j>=1']=n-20; G['beta2']=Q(1,2)*n-18
D=2*n-6; BL=Q(1,2)*n*(n-1); F1=n; F2=2*n+2
G['r0']=2*n*D-6*BL; G['big excl']=D-Q(7,4)*n-2
for c,nm in((P([3]),'3'),(e+1,'end')): G['r1 first '+nm]=A(c)-F1
for c,nm in((P([5]),'5'),(e+1,'end')): G['r1 second '+nm]=A(c)-F2; G['R '+nm]=A(c)-2*n
for F,L in((F1,n),(F2,P([2]))): G['r1 rest %d'%F.c[0]]=(2*n-L)*D-6*(n*n-phi+2*F)
G['r2 a']=(2*n-n-2)*D-6*(n*n-phi+F1+F2); G['r2 b']=(2*n-4)*D-6*(n*n-phi+2*F2)
G['no big']=base-(n*n-phi+2*F2); G['R large']=3*phi-2*n*n-8*n; G['r3']=3*phi-2*n*n-6*F2; G['small']=n-13
bad=[k for k,p in G.items() if min(p.c)<0 or p.c[0]<=0]
print(len(G),'inequalities, not confirmed:',bad)
