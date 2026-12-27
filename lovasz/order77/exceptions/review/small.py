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
inp=[];B2=[];names=[x.strip() for x in ['abcabcbcbcbcbcbcabcabcbcbcbcbcbc & abcbcbcbcbabcbcbcbcbcbcbabcbcbcbcbabcbcbcbcbcbcb']]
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

o=list(map(int,O[0].split()));G={(o[1+3*i],o[2+3*i]):o[3+3*i] for i in range(o[0])}
W=10**9
for ww in(12,):
    cur={(0,0):0};worst=(W,);cases=0;b2=B2[0]
    # 7N^2 <= 4 P S with P=40, S as in ORDER5 section 6
    nm=0
    for n in range(1,400):
        N=2*n;S=N+max(0,N-2*m-1)+3*max(0,N-b2)+sum(max(Fr(0),N-Fr(b2*(j+2),5)) for j in range(5,2000) if 5*N>b2*(j+2))
        if m*N*N<=4*40*S:nm=n
    for n in range(1,nm+1):
        nx={}
        for (a,b),v in cur.items():
            for (z,c),g in G.items():
                if a+z<=8:
                    k=(a+z,b+c);u=v+g
                    if nx.get(k,W)>u:nx[k]=u
        cur=nx
        if n==1:continue
        for q in range(9):
            for p in range(9-q):
                for e in range(33):
                    t=m*n-2*e-2*p-q
                    if t<0 or t%3 or t+e+p>n*(n-1)//2:continue
                    cases+=1;worst=min(worst,(cur.get((q,t),W)-n*n,n,p,q,e))
    print('b2',b2,'nmax',nm,'cases',cases,'least',worst,'largest z in G',max(z for z,_ in G))
