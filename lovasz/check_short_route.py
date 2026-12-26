# Pappus configuration: points of (Z/3)^2, lines y = m x + k. Group: affine maps keeping the vertical direction.
from itertools import product
from fractions import Fraction as F
pts=list(product(range(3),repeat=2)); ix={p:i for i,p in enumerate(pts)}
lines={frozenset(ix[x,(m*x+k)%3] for x in range(3)) for m in range(3) for k in range(3)}
G=[tuple(ix[(p*x+t)%3,(q*x+r*y+u)%3] for x,y in pts) for p in(1,2) for r in(1,2) for q in range(3) for t in range(3) for u in range(3)]
mul=lambda g,h:tuple(g[h[i]] for i in range(9)); e=tuple(range(9))
def order(g):
    n,x=1,g
    while x!=e:x=mul(x,g);n+=1
    return n
def gen(S):
    seen={e};q=[e]
    for g in q:
        for s in S:
            h=mul(g,s)
            if h not in seen:seen.add(h);q.append(h)
    return seen
inv=[g for g in G if order(g)==2]; found=None
for b in inv:
  if b[0]!=0: continue
  for c in inv:
    if c==b or c[0]!=0 or order(mul(b,c))!=3: continue
    for a in inv:
      if order(mul(a,b))!=3 or a in(b,c): continue
      H=gen([a,b,c]); L=frozenset((0,a[0],b[a[0]]))
      if len(H)==54 and L in lines and {frozenset(g[i] for i in L) for g in H}==lines: found=(a,b,c)
print(len(G),len(lines),"group found:",found, "|ac|=",found and order(mul(found[0],found[2])))
# rational drawing: search small coordinates with all 9 triples collinear, no more coincidences
import random
def line(p,q): return (p[1]-q[1],q[0]-p[0],p[0]*q[1]-q[0]*p[1])
def meet(l,m):
    d=l[0]*m[1]-m[0]*l[1]
    return None if d==0 else (F(l[1]*m[2]-m[1]*l[2],d),F(l[2]*m[0]-m[2]*l[0],d))
A=[(F(0),F(0)),(F(1),F(0)),(F(3),F(0))]; B=[(F(0),F(1)),(F(1),F(2)),(F(5),F(6))]
C=[meet(line(A[i],B[j]),line(A[j],B[i])) for i,j in((1,2),(0,2),(0,1))]
P=A+B+C; col=lambda i,j,k:sum(x*y for x,y in zip(line(P[i],P[j]),(P[k][0],P[k][1],1)))==0
T=[(0,1,2),(3,4,5),(6,7,8)]+[t for (i,j),k in zip(((1,2),(0,2),(0,1)),range(3)) for t in((i,3+j,6+k),(j,3+i,6+k))]
print("distinct x:",len({p[0] for p in P}),len(set(P)),"collinear:",[col(*t) for t in T])
# same configuration? (point is on 3 lines, non-collinear pairs form 3 triangles => AG(2,3) minus a class)
non={i:[j for j in range(9) if j!=i and not any(i in t and j in t for t in T)] for i in range(9)}
print(all(len(v)==2 and v[1] in non[v[0]] for v in non.values()))
# general counting lemma: at most |Y| - 2 distinct triples inside Y (here every point is on 3 triples, mu = 1)
from itertools import combinations
worst=max(sum(set(t)<=set(Y) for t in T)-(k-2) for k in range(2,9) for Y in combinations(range(9),k))
print("counting lemma, largest excess (must be <= 0):",worst)
