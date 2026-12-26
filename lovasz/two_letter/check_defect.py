# Exact check of identity (D) in DEFECT.md on random regular systems of triples, random partitions and random blocks.
import random
from fractions import Fraction as F
from itertools import combinations
random.seed(3)
def comps(ts,part):
    # connected components of a set of triples after contracting the parts
    up={}
    def f(x):
        while up[x]!=x:x=up[x]
        return x
    for t in ts:
        for p in t: up.setdefault(part[p],part[p])
        for p in t[1:]: up[f(part[t[0]])]=f(part[p])
    g={}
    for t in ts: g.setdefault(f(part[t[0]]),[]).append(t)
    return list(g.values())
ok=big=0
while ok<20000:
    v=3*random.randint(3,6);m=random.randint(2,5);T=[]
    for _ in range(m):
        o=list(range(v));random.shuffle(o);T+=[tuple(o[i:i+3]) for i in range(0,v,3)]
    lam=random.randint(1,5);k0=random.randint(lam,min(v-1,lam+3))
    part=[0]*k0+[random.randint(1,v) for _ in range(v-k0)] # part 0 = Y0
    P={}
    for p,x in enumerate(part):P.setdefault(x,[]).append(p)
    # triples touching three parts go to random connected blocks, all others have rank <= 1 or 0
    three=[t for t in T if len({part[p] for p in t})==3];col=[random.randint(0,3) for _ in three]
    Q=[c for a in range(4) for c in comps([t for t,b in zip(three,col) if b==a],part)]
    n=[len({part[p] for t in q for p in t}) for q in Q]
    value=v-len(P)+sum((x-1)//2 for x in n)         # min-max value of all triples
    lhs=2*value-v                                    # equals sum c + sum f
    def cnt(Y,kind):
        r=0
        for t in T:
            i=[part[p]==Y for p in t].count(True);d=len({part[p] for p in t})
            if kind=='q' and i==2:r+=1
            if kind=='l' and i==1 and d==2:r+=1
            if kind=='x' and i==1 and d==2 and [part[p]==0 for p in t].count(True)==2:r+=1
        return F(r,m)
    r={Y:sum(Y in {part[p] for t in q for p in t} for q in Q) for Y in P}
    has=[0 in {part[p] for t in q for p in t} for q in Q];par=[1-x%2 for x in n]
    rhs=len(P[0])-2+(1 if len(P[0])==1 else 0)+cnt(0,'l')-sum(1+p for p,h in zip(par,has) if not h)-sum(p for p,h in zip(par,has) if h)
    for Y in P:
        if Y==0:continue
        y=cnt(Y,'l')-cnt(Y,'x');k=len(P[Y])
        rhs+= (r[Y]-1+y) if k==1 else (r[Y]+k-2-cnt(Y,'q')+y)
    if len(P[0])==1: continue
    assert lhs==rhs,(lhs,rhs);ok+=1;big+=len(Q)>0
print("identity holds in",ok,"random cases,",big,"with big blocks")
