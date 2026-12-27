# own version of section 5/6: exact sets S (side 1), S2 (side 2); graph of arcs from geometry; which states leave no usable side
import sys;sys.argv=['x','77']
from l77 import *
import pickle
opW,info,LK,WW,cr,ov=pickle.load(open('st.pkl','rb'));tau,P=getP();seen,orb=orbits(P);fs=frozenset
rows=lambda f:[x.rstrip('\n').split('\t') for x in open(DIR+f'out/{f}.tsv') if x[0]!='#']
oid={p:seen[el(p)] for p in opW};name={o:p for p,o in oid.items()}
clos=[x.strip() for x in open(DIR+'in/closers.txt')]
E1w=['abcbabcb','bcbcbcbcbcabca'];A=[p for p in opW if p not in E1w]
clX={fs(n.split(' & 2:')) for n in clos if ' & 2:' in n};assert not [n for n in clos if ' & 2:' not in n and '&' in n and WW[fs(n.split(' & '))]=='open']
clW={fs(n.split(' & ')) for n in clos if ' & 2:' not in n and '&' in n};print('closers: cross',len(clX),'WW',clW)
okW=lambda p,q:not WW[fs((p,q))].startswith('exc') and fs((p,q)) not in clW
okX=lambda p,q:not cr[fs((p,q))].startswith('exc') and fs((p,q)) not in clX
Ss=[fs()];lay=[fs()]
while lay:
    nx={C|{w} for C in lay for w in A if w not in C and all(okW(w,x) for x in C)};Ss+=nx;lay=nx
good={p for p in opW if not info[p][1] and all(t[0]=='L' for t in info[p][0])};mixed={p for p in opW if any(t[1] in('xy','yx') for t in info[p][0])}
print('sets',len(Ss),'max',max(map(len,Ss)),'l-gon only',len(good))
sg={}
for p in A:
    o=orb[oid[p]]
    if info[p][1]:continue
    s0=next(iter(o[el(p)]))
    for x,s in o.items():sg[x]=(p,next(iter(s))*s0)
idx={}
for i in range(m):
    for z in('','b'):idx[dm('bc'*i,z)]=i
arcs={'x':range(1,m-1),'y':range(1,m)};nodes=[(z,j) for z in'xy' for j in arcs[z]]
# walk along l-gons once: list of all candidate returns
walk=[]
for z,j in nodes:
    for d in(dm('bc'*j),dm('bc'*j,'b')):
        g=('a' if z=='y' else '')+d;L=[]
        for step in range(1,l+1):
            g+='a';H=set()
            for be in('','a'):
                for e in D:
                    w=g+inv(e)+be
                    if len(w)%2:continue
                    x=el(w)
                    if x in tau:H.add((None,tau[x],'xy'[be=='a'],idx[e]))
                    elif x in sg:H.add((sg[x][0],sg[x][1],'xy'[be=='a'],idx[e]))
            L.append(H);g+='c'
        walk.append(((z,j),L))
def lgon(S):
    E=[]
    for a,L in walk:
        for k,H in enumerate(L):
            h={x for x in H if x[0] is None or x[0] in S}
            if h:break
        else:raise Exception
        assert k>=1 and len({(x[2],x[3]) for x in h})==1,(S,a,h)      # exit point not in Z; same arrival
        for q,v,z2,j2 in h:
            assert j2 in arcs[z2];E.append((a,(z2,j2),{('t' if q is None else q):v}))
    return E
XL=[]
for p,fr,to,v,w,d1,d2 in LK:
    a=(fr[0],idx[dm(w[(fr[0]=='y'):].split('a')[0])]);b=(to[0],idx[dm(d2)])
    assert a[1]==idx[dm(fr[1:])] if not fr[1:].isdigit() else a[1]==int(fr[1:])
    assert b[1]==(int(to[1:]) if to[1:].isdigit() else idx[dm(to[1:])]) and a in nodes and b in nodes
    q=None
    if len(p)>1:q=name[seen[el(sw(p[1]))]];assert q==sw(p[1])
    assert name[seen[el(p[0])]]==p[0];XL.append((p[0],q,a,b,v))
def hermite(vs,n):       # is e_0 in the lattice spanned by vs? eliminate from the last coordinate
    R=[list(v) for v in vs if any(v)]
    for c in range(n-1,0,-1):
        while 1:
            N=[r for r in R if r[c]]
            if len(N)<2:break
            q=min(N,key=lambda r:abs(r[c]))
            for r in N:
                if r is not q:
                    f=r[c]//q[c]
                    for i in range(n):r[i]-=f*q[i]
        R=[r for r in R if not r[c]]
    from math import gcd
    g=0
    for r in R:g=gcd(g,r[0])
    return g==1
import functools
LG={}
def usable(S,S2):
    if not S:return True
    if not S<=good:return False
    if S not in LG:LG[S]=lgon(S)
    E=list(LG[S])
    for p,q,a,b,v in XL:
        if p in S and (q is None or q in S2):
            h={'t':v[0],p:v[1]}
            if q:h['~'+q]=v[2]
            E.append((a,b,h))
    G=['t']+sorted({k for e in E for k in e[2]}-{'t'});n=len(G);E=[(a,b,tuple(h.get(k,0) for k in G)) for a,b,h in E]
    left=set(nodes);cs=[]
    while left:
        r=min(left);pot={r:(0,)*n};ch=True
        while ch:
            ch=False
            for a,b,v in E:
                if a in pot and b not in pot:pot[b]=tuple(x+y for x,y in zip(pot[a],v));ch=True
                elif b in pot and a not in pot:pot[a]=tuple(x-y for x,y in zip(pot[b],v));ch=True
        cyc={tuple(x+y-w for x,y,w in zip(pot[a],v,pot[b])) for a,b,v in E if a in pot}
        if not hermite(cyc,n):return False
        cs.append(set(pot));left-=set(pot)
    if len(cs)==1:return True
    return len(cs)==2 and all(len({z for z,_ in c})==1 for c in cs) and not S&mixed
B=[S for S in Ss if not usable(S,fs())];print('not usable alone',len(B))
ovl=set()
for S in B:
    I=None
    for p in S:
        o={y for y in T[2] if not ov[p,y].startswith('exc') and not ov[p,y].startswith('fin')};I=o if I is None else I&o
    if I:ovl.add((S,tuple(word(y) for y in I)))
print('overlap of side 2 not shown:',[(sorted(S),w) for S,w in ovl])
F=[]
for i,S in enumerate(B):
    N={q for q in A if all(okX(p,q) for p in S)}
    for S2 in B[i:]:
        if S2<=N and not usable(S,S2) and not usable(S2,S):F.append((S,S2))
le=lambda a,b:(a[0]<=b[0] and a[1]<=b[1]) or (a[0]<=b[1] and a[1]<=b[0])
F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
for x in F:
    if not any(le(y,x) for y in mn):mn.append(x)
th={fs(x.split()) for x in open(DIR+'in/exceptions.txt')}
print('states',len(F),'minimal',len(mn),'all single pairs',all(len(a)==len(b)==1 for a,b in mn),'same as exceptions.txt',{a|b for a,b in mn}==th)
pickle.dump((F,mn),open('states.pkl','wb'))
