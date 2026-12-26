#!/usr/bin/env python3
"""Second check, sharing no code with the C++ programs. Python 3, standard library only.
Usage: python3 verify.py table FILE.tsv ...   re-runs every enumeration of the tables by gluing relator loops and folding
       python3 verify.py cycle FILE.txt ...   walks a Hamilton cycle written by survivors.cpp
       python3 verify.py ineq                 the numerical inequalities of ORDER6.md, exact integers
Folding: start with one vertex, glue at each vertex a closed path for each relator, identify vertices whenever two equal letters leave one
vertex. Every path that closes in such a graph is a consequence of the relations. When the graph is complete it is the coset graph."""
import sys
class Fold:
    def __init__(s): s.adj=[{}]; s.up=[0]; s.alive=1
    def find(s,x):
        while s.up[x]!=x: s.up[x]=s.up[s.up[x]]; x=s.up[x]
        return x
    def edge(s,x,g,y):                      # add an undirected edge with letter g and fold
        todo=[(x,g,y)]
        while todo:
            x,g,y=todo.pop(); x=s.find(x); y=s.find(y)
            for p,q in ((x,y),(y,x)):
                p=s.find(p); q=s.find(q); z=s.adj[p].get(g)
                if z is None: s.adj[p][g]=q
                else:
                    z=s.find(z)
                    if z!=q:
                        if s.adj[z].__len__()>s.adj[q].__len__(): z,q=q,z
                        if s.find(0)==z: z,q=q,z
                        s.up[z]=q; s.alive-=1
                        for h,w in s.adj[z].items(): todo.append((q,h,w))
                        s.adj[z]={}
                    s.adj[s.find(p)][g]=s.find(s.adj[s.find(p)].get(g,q))
    def step(s,x,g):
        y=s.adj[x].get(g); return None if y is None else s.find(y)
    def loop(s,x,w):
        x=s.find(x); i=0; j=len(w); f=b=x
        while i<j:
            y=s.step(f,w[i])
            if y is None: break
            f=y; i+=1
        while j>i:
            y=s.step(b,w[j-1])
            if y is None: break
            b=y; j-=1
        if i==j:
            if f!=b: s.glue(f,b)
            return
        while j-i>1:
            s.adj.append({}); n=len(s.adj)-1; s.up.append(n); s.alive+=1
            s.edge(f,w[i],n); f=s.find(n); i+=1
        s.edge(f,w[i],b)
    def glue(s,x,y):
        x=s.find(x); y=s.find(y)
        if x==y: return
        if y==s.find(0): x,y=y,x
        s.up[y]=x; s.alive-=1; old=s.adj[y]; s.adj[y]={}
        for h,w in old.items(): s.edge(x,h,w)
def enum(rel,sub,limit):
    s=Fold()
    for g in sub: s.edge(0,g,0)
    x=0
    while x<len(s.adj):
        if s.up[x]==x:
            for w in rel:
                if s.up[x]!=x: break
                s.loop(x,w)
            if s.up[x]==x:
                for g in 'abc':
                    if g not in s.adj[x]:
                        s.adj.append({}); n=len(s.adj)-1; s.up.append(n); s.alive+=1; s.edge(x,g,n)
        x+=1
        if s.alive>limit: return s,False
    return s,True
def trace(s,w,x=0):
    x=s.find(x)
    for g in w:
        x=s.step(x,g)
        if x is None: return None
    return x
def base(l,m): return ['ab'*3,'bc'*m,'ac'*l]
def table(files):
    allok=True
    for f in files:
        n=bad=0
        for line in open(f):
            if line[0]=='#': continue
            step,l,m,rels,idx,order,ver=line.rstrip('\n').split('\t'); l=int(l); m=int(m); n+=1
            R=base(l,m)+rels.split(' , '); ok=False
            if idx!='-':
                s,c=enum(R,'bc',300000); ok=c and s.alive==int(idx)
            if ver.startswith('excluded') and 'points' not in ver:
                lhs,rhs=ver[10:].split(' = '); 
                import re
                p=re.match(r'\((\w+)\)\^(\d+)$',lhs); left=p.group(1)*int(p.group(2)) if p else lhs.replace('(','').replace(')','')
                right='' if rhs=='1' else rhs; good=False
                for lim in (3000,100000,1000000):
                    s,c=enum(R,'',lim); u=trace(s,left); w=trace(s,right)
                    if u is not None and u==w: good=True; break
                    if c: break
                ok=good and (ok or idx=='-')
            elif idx=='-': ok=True              # a survivor that does not close: nothing is claimed
            if not ok: bad+=1; print('  MISMATCH',line.strip())
        print(f'{f}: {n} relations re-checked, {bad} mismatches',flush=True); allok&=bad==0
    return allok
def cycle(files):
    allok=True
    for f in files:
        h,rel,w=open(f).read().split('\n')[:3]; l,m,N=map(int,h.split()); s,c=enum(base(l,m)+[rel],'',4000000)
        x=s.find(0); seen=set()
        for g in w: seen.add(x); x=s.step(x,g)
        ok=c and s.alive==N==len(w)==len(seen) and x==s.find(0); allok&=ok
        print(f'{f}: l={l} m={m} relator {rel}: |E|={s.alive}, word of length {len(w)} visits {len(seen)} elements and closes: {ok}',flush=True)
    return allok
def ineq():
    def turan(i,r): q,t=divmod(i,r); return (i*i-t*(q+1)**2-(r-t)*q*q)//2
    allok=True
    for l,n,k,r in ((6,5,4,None),(8,5,5,3),(8,7,5,None),(10,7,6,7)):   # r: Gamma has no complete graph on r+1 points
        d=2*n; e=lambda i:i*(i-1)//2 if r is None else turan(i,r)
        phi=min([d*k]+[d*i-2*e(i) for i in range(k,2*k-1)]); M=2*l*(n-1)
        two=(3*phi,4*l+M); many=min(((r0+r1)*phi-2*((r0-2)*n+l+2*r1)-M) for r0 in range(60) for r1 in range(60) if r0+r1>=3)
        # coefficients of r0 and r1 are positive, so the range is enough
        ok=two[0]>two[1] and many>0 and phi>2*n and phi>4 and l<2*n; allok&=ok
        print(f'(l,m)=({l},{n}): phi={phi} M={M}; two sets: {two[0]} > {two[1]}; three or more: least difference {many} > 0: {ok}')
    return allok
r={'table':table,'cycle':cycle}[sys.argv[1]](sys.argv[2:]) if sys.argv[1]!='ineq' else ineq()
print('ALL OK' if r else 'FAILED'); sys.exit(not r)
