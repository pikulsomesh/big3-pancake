# own check of section 6: graph of arcs with voltages in Z^3 (powers of t, p, p')
from lists57 import *
from math import gcd
tau,P=getP();seen,orb=orbits(P)
tp=lambda x:tuple(x)
cases={}
for ln in open(DIR+'in/links.in'):
    r=ln.rstrip('\n').split('|')
    if r[0]==K:cases.setdefault((r[1],r[2]),[]).append(r)
def arcs(z):return range(1,m-1) if z=='x' else range(1,m)
idx={}
for i in range(m):
    for z in('','b'):idx[dm('bc'*i,z)]=i
def lat(vs):   # is (1,0,0) in the lattice? integer row reduction
    R=[list(v) for v in vs if any(v)];piv=[]
    for c in(2,1,0):
        while True:
            N=[r for r in R if r[c]]
            if len(N)<=1:break
            N.sort(key=lambda r:abs(r[c]));q=N[0]
            for r in N[1:]:
                f=r[c]//q[c]
                for i in range(3):r[i]-=f*q[i]
        N=[r for r in R if r[c]]
        if N:R.remove(N[0]);piv.append((c,N[0]))
    return [r for c,r in piv if c==0],piv
for (nam,ps),L in cases.items():
    p=ps.split(';')[0];o=orb[seen[el(p)]];s0=next(iter(o[el(p)]))
    E=[];
    for z in 'xy':
        for j in arcs(z):
            for d in(dm('bc'*j),dm('bc'*j,'b')):
                g=('a' if z=='y' else '')+d;path=0
                for step in range(1,l+1):
                    g+='a';hits=set()
                    for be in('','a'):
                        for e in D:
                            w=g+inv(e)+be
                            if len(w)%2:continue
                            x=el(w)
                            if x in tau:hits.add(((tau[x],0,0),'xy'[be=='a'],idx[e]))
                            elif x in o:
                                (sg,)=o[x];hits.add(((0,sg*s0,0),'xy'[be=='a'],idx[e]))
                    if hits:break
                    g+='c'
                assert len(hits)==1 and step>=2,(hits,step)   # step 1 would mean the exit point is in Z
                (v,z2,j2),=hits;assert j2 in arcs(z2);E.append(((z,j),(z2,j2),v))
    n1=len(E)
    for r in L:
        fr,to,v,w,d1,d2=r[3:];st='a'*(fr[0]=='y')+fr[1:]
        assert w.startswith(st+'a') or w.startswith(st) and dm(w[len('a'*(fr[0]=='y')):].split('a')[0]) in(dm(fr[1:]),dm(fr[1:],'b'))
        first=dm(w[(fr[0]=='y'):].split('a')[0]);assert idx[first] in arcs(fr[0]) and idx[dm(d2)] in arcs(to[0]) and idx[dm(d2)]==idx[dm(to[1:])]
        E.append(((fr[0],idx[first]),(to[0],idx[dm(d2)]),tuple(map(int,v.split(',')))))
    nodes=[(z,j) for z in'xy' for j in arcs(z)];pot={nodes[0]:(0,0,0)};cyc=[]
    ch=True
    while ch:
        ch=False
        for a,b,v in E:
            if a in pot and b not in pot:pot[b]=tuple(x+y for x,y in zip(pot[a],v));ch=True
            elif b in pot and a not in pot:pot[a]=tuple(x-y for x,y in zip(pot[b],v));ch=True
    cyc=[tuple(x+y-w for x,y,w in zip(pot[a],v,pot[b])) for a,b,v in E if a in pot and b in pot]
    a0,piv=lat(cyc)
    print(K,nam,'arcs',len(nodes),'reached',len(pot),'l-gon links',n1,'others',len(L),'lattice',piv,'contains t:',bool(a0) and abs(a0[0][0])==1)
