from lists import *
import itertools,functools
ex=[d for d in D if d not in('','b')]
pts=['']+[d+'a' for d in D]+[d+'a'+e+'a' for d in D for e in ex]
def ypart(w):               # cyclic word -> D-parts
    k=w.index('a');w=w[k:]+w[:k];return tuple(dm(x) for x in w.split('a')[1:])
@functools.lru_cache(None)
def forms(y):               # all fully reduced cyclic forms reachable by aa=1, aba=bab, acaca=cacac
    y=canon(y);n=len(y);out=set();
    if n<=1: return frozenset([y])
    red=False
    for z in (y,tuple(di(x) for x in y[::-1])):
      for i in range(n):
        w=z[i:]+z[:i]
        if w[0]=='':
            red=True; out|=forms((dm(w[-1],w[1]),)+w[2:-1]) if n>2 else {('triv?',)}
        if w[0]=='b':
            red=True; out|=forms((dm('b',w[1],'b'),)) if n==2 else forms((dm('b',w[1]),)+w[2:-1]+(dm(w[-1],'b'),))
        if n>=3 and w[0]==w[1]=='c':
            red=True; out|=forms(('c',dm('c',w[2],'c'))) if n==3 else forms(('c',dm('c',w[2]))+w[3:-1]+(dm(w[-1],'c'),))
    return frozenset(out) if red else frozenset([y])
rel={}
for i,j in itertools.combinations(range(91),2):
    for d in D:
        w=pts[i][::-1]+pts[j]+d
        if len(w)%2 or 'a' not in w: continue
        for c in forms(ypart(w)):
            if len(c)>=3: rel.setdefault(c,set()).add((i,j))
allT={y for r in(3,4) for y in T[r]}
print('classes met',len(rel),'all in T3/T4',set(rel)<=allT)
mate={d:dm(d,'b') for d in D};half=[d for d in D if len(d)%2==0]
import sys
sets=[l.strip() for l in open('../in/sets.in')]
nmax=[0,2,8,15,22];tot=set()
for ln in sets:
    R=set()
    if ln!='none':
        for w in ln.split(' & '): R|=forms(ypart(w))
    par=list(range(91))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for c in R:
        for i,j in rel.get(c,()): par[f(i)]=f(j)
    cl=[f(i) for i in range(91)];b2=len(set(cl))
    near={cl[1+i]:i for i in range(10)};assert len(near)==10 and cl[0] not in near
    ends=[[cl[pts.index(d+'a'+e+'a')] for e in ex] for d in D]
    G={}
    for A in range(1024):
        al=[i for i in range(10) if A>>i&1];z=b=0
        for h in half:
            k=(A>>D.index(h)&1)+(A>>D.index(mate[h])&1);z+=k==0;b+=k==2
        # new points certainly reached: distinct classes, not x, not a neighbour (paths to a neighbour outside B do not exist, so drop them)
        paths=[t for i in al for t in ends[i]]
        # inside B, second step to exit of same triple excluded already; subtract nothing else
        full=[t for t in paths if not(t in near and not A>>near[t]&1)]
        new=set(t for t in full if t!=cl[0] and t not in near);loss=len(full)-len(new)
        g=1+len(al)**2-2*b-loss
        G[z,b]=min(G.get((z,b),999),g)
    # least sum over n points
    INF=10**9;cur={(0,0):0};worst=INF;cases=0
    for n in range(1,23):
        nx={}
        for (a,b),v in cur.items():
            for (z,c),g in G.items():
                if a+z<=4:
                    k=(a+z,b+c)
                    if nx.get(k,INF)>v+g:nx[k]=v+g
        cur=nx
        for F_ in range(1,5):
            if n>nmax[F_]:continue
            for q in range(F_+1):
                for e in range(7*F_+1):
                    t=5*n-2*e-2*(F_-q)-q
                    if t<0 or t%3 or t+e+F_-q>n*(n-1)//2:continue
                    cases+=1;worst=min(worst,cur.get((q,t),INF)-n*n)
    print(b2,[G[0,b] for b in range(6)],G[1,0],'cases',cases,'least margin',worst,ln[:70],flush=True)
