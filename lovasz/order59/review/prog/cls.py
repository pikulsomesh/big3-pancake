# classes of paths for each set of relations; output for cnt.cpp. usage: cls.py K setsfile [minus]
import sys;K0=sys.argv[1];F=sys.argv[2];sys.argv=['x',K0]
from l59 import *
pts=['']+[d+'a' for d in D]+[d+'a'+e+'a' for d in D for e in ex];N0=len(pts);assert N0==4*m*m-2*m+1
@functools.lru_cache(None)
def forms(y):
    y=canon(y);n=len(y)
    if n<=1:return frozenset([y])
    out=set();red=False
    for z in(y,tuple(IV[x] for x in y[::-1])):
        for i in range(n):
            w=z[i:]+z[:i]
            if w[0]=='':
                red=True;out|=forms((MU[w[-1],w[1]],)+w[2:-1]) if n>2 else {('t',)}
            if w[0]=='b':
                red=True;out|=forms((dm('b',w[1],'b'),)) if n==2 else forms((MU['b',w[1]],)+w[2:-1]+(MU[w[-1],'b'],))
            if l==5 and n>=3 and w[0]==w[1]=='c':
                red=True;out|=forms(('c',dm('c',w[2],'c'))) if n==3 else forms(('c',MU['c',w[2]])+w[3:-1]+(MU[w[-1],'c'],))
    return frozenset(out) if red else frozenset([y])
rl={}
for i,j in itertools.combinations(range(N0),2):
    for d in D:
        w=pts[i][::-1]+pts[j]+d
        if len(w)%2 or 'a' not in w:continue
        for c in forms(ypart(w)):
            if len(c)>=3:rl.setdefault(c,set()).add((i,j))
T34={y for r in(3,4) for y in T[r]}
print(K,'classes met',len(rl),'extra',len(set(rl)-T34),'missing',len(T34-set(rl)),file=sys.stderr)
mate=[D.index(dm(d,'b')) for d in D]
for ln in open(F):
    ln=ln.strip();R=set()
    if ln!='none':
        for w in ln.split(' & '):R|=forms(ypart(w))
    par=list(range(N0))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for c in R:
        for i,j in rl.get(c,()):par[f(i)]=f(j)
    print(m,*mate,*[f(i) for i in range(N0)],ln.replace(' ',''))
