import sys;sys.argv=["x","77"]
from l77 import *
import subprocess
from fractions import Fraction as Fr
pts=['']+[d+'a' for d in D]+[d+'a'+e+'a' for d in D for e in ex];N0=len(pts);assert N0==4*m*m-2*m+1
cc=dm('c')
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
            if l==7 and n==4 and w[:3]==(cc,cc,cc):
                red=True;out|=forms((cc,cc,MU[MU[cc,w[3]],cc]))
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
print(K,'classes met',len(rl),'= T3+T4','extra',len(set(rl)-{y for r in(3,4) for y in T[r]}),'missing',sum(1 for y in {y for r in(3,4) for y in T[r]}-set(rl)),'missing that do not contain ccc',sum(1 for y in {y for r in(3,4) for y in T[r]}-set(rl) if 'ccc' not in [''.join('c' if v==cc else '.' for v in (y+y)[i:i+3]) for i in range(len(y))]),flush=True)
mate=[D.index(dm(d,'b')) for d in D]
inp=[];B2=[];names=[x.strip() for x in open(DIR+f'in/sets.in')]
for ln in names:
    R=set()
    if ln!='none':
        for w in ln.split(' & '):R|=forms(ypart(w))
    par=list(range(N0))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for c in R:
        for i,j in rl.get(c,()):par[f(i)]=f(j)
    cl=[f(i) for i in range(N0)];b2=len(set(cl));B2.append(b2);assert len(set(cl[:1+2*m]))==1+2*m
    w=2*m-2;inp.append(' '.join(map(str,[m]+mate+[cl[0]]+cl[1:1+2*m]+cl[1+2*m:])))
O=subprocess.run(['./count57'],input='\n'.join(inp)+'\n',capture_output=True,text=True).stdout.strip().split('\n');assert len(O)==len(names)
theirs=open(DIR+f'out/step3.txt').read()
def nmax(f,b2):      # inequality (3) with (4): m N^2 <= 4(2m-2) f S
    best=0
    for n in range(1,400):
        N=2*n;S=N+max(0,N-2*m-1)+3*max(0,N-b2)+sum(max(Fr(0),N-Fr(b2*(j+2),5)) for j in range(5,2000) if 5*N>b2*(j+2))
        if m*N*N<=4*(2*m-2)*f*S:best=n
    return best
W=10**9;tot=0;L=(W,);bad=0
for ln,b2,o in zip(names,B2,O):
    o=list(map(int,o.split()));G={(o[1+3*i],o[2+3*i]):o[3+3*i] for i in range(o[0])};nm=[0]+[nmax(f,b2) for f in range(1,m)]
    cur={(0,0):0};cases=set()
    for n in range(1,max(nm)+1):
        nx={}
        for (a,b),v in cur.items():
            for (z,c),g in G.items():
                if a+z<=12:
                    k=(a+z,b+c);u=v+g
                    if nx.get(k,W)>u:nx[k]=u
        cur=nx
        if n<3:continue
        for f in range(1,m):
            if n>nm[f]:continue
            for q in range(f+1):
                for t0 in range(min(f,n)+1):
                    for e in range(9*f+1):
                        t=m*n-2*e-2*(f-q)-q-t0
                        if t<0 or t%3 or t+e+f-q>n*(n-1)//2:continue
                        tot+=1;v=cur.get((q+t0,t),W)-n*n;bad+=v<=0
                        if v<L[0]:L=(v,n,f,q,t0,e,b2,ln)
print('sets',len(names),'least b2',min(B2),'largest z',max(z for z,_ in G),'cases',tot,'bad',bad,'least',L)
