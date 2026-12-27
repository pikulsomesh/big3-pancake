# own version of section 5/6: exact sets S (side 1), S2 (side 2); graph of arcs from geometry; which states leave no usable side
import sys;sys.argv=['x','77']
from l77 import *
import pickle,collections
opW,info,LK,WW,cr,ov=pickle.load(open('st.pkl','rb'));LK=LK+pickle.load(open('lk2.pkl','rb'))+pickle.load(open('lk3.pkl','rb'));tau,P=getP();seen,orb=orbits(P);fs=frozenset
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

RING={('x',dm(e)) for e in('','b','c','cb')}|{('y',dm(e)) for e in('','b')}
exits=[(z,d) for z in'xy' for d in D if (z,d) not in RING]
def hits(w0):
    H=set()
    for be in('','a'):
        for e in D:
            w=w0+inv(e)+be
            if len(w)%2:continue
            x=el(w)
            if x in tau:H.add((None,tau[x],'xy'[be=='a'],e))
            elif x in sg:H.add((sg[x][0],sg[x][1],'xy'[be=='a'],e))
    return H
walk={}
for z,d in exits:
    g=('a' if z=='y' else '')+d;L=[];
    for step in range(1,l+1):g+='a';L.append(hits(g));g+='c'
    walk[z,d]=L
own={z:hits('a' if z=='y' else '') for z in'xy'}
sel=lambda H,S:{x for x in H if x[0] is None or x[0] in S}
def build(S):
    """edges, per-exit data. None = a coincidence that is not allowed; 'imp' = S is not the full set"""
    for z in'xy':
        if {(x[1],x[2]) for x in sel(own[z],S)}!={(0,z)}:return None,'eq'
    hit={};
    for e in exits:
        h=sel(walk[e][0],S)
        if len({(x[2],x[3]) for x in h})>1:return None,'two'
        if h:hit[e]=h
    free=[e for e in exits if e not in hit];E=[];arc=set();drop=0;seg=[]
    for e in free:
        f=(e[0],dm(e[1],'b'))
        if f in RING:return None,'ring'
        if f in free:E.append((e,f,{}));arc|={e,f}
        else:
            drop+=1
            for q,v,z2,e2 in hit[f]:
                h=(z2,dm(e2,'b'))
                if h not in free:return None,'imp'
                E.append((e,h,{('t' if q is None else q):v}))
    for e in exits:
        if e in hit and (e[0],dm(e[1],'b')) in hit:return None,'three'
    for e in free:
        for k in range(1,l):
            h=sel(walk[e][k],S)
            if h:break
        else:return None,'never'
        if len({(x[2],x[3]) for x in h})!=1:return None,'imp'
        for q,v,z2,e2 in h:
            if (z2,e2) not in free:return None,'imp'
            E.append((e,(z2,e2),{('t' if q is None else q):v}))
        seg.append((e,(z2,e2),k))
    C=collections.Counter()
    for a,b,k in seg:C[a,b,k]+=1;C[b,a,k]-=1
    if any(C.values()):return None,'imp'
    return (free,E,arc,drop,seg),''
XL=[]
for p,fr,to,v,w,d1,d2 in LK:
    a=(fr[0],idx[dm(w[(fr[0]=='y'):].split('a')[0])]);b=(to[0],idx[dm(d2)])
    assert a[1]==idx[dm(fr[1:])] if not fr[1:].isdigit() else a[1]==int(fr[1:])
    assert b[1]==(int(to[1:]) if to[1:].isdigit() else idx[dm(to[1:])])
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
LG={};SEG={}

IMP=set()
def comp(E,nodes):
    G=['t']+sorted({k for e in E for k in e[2]}-{'t'});n=len(G);E=[(a,b,tuple(h.get(k,0) for k in G)) for a,b,h in E];left=set(nodes);out=[]
    while left:
        r=min(left);pot={r:(0,)*n};ch=True
        while ch:
            ch=False
            for a,b,v in E:
                if a in pot and b not in pot:pot[b]=tuple(x+y for x,y in zip(pot[a],v));ch=True
                elif b in pot and a not in pot:pot[a]=tuple(x-y for x,y in zip(pot[b],v));ch=True
        cyc={tuple(x+y-w for x,y,w in zip(pot[a],v,pot[b])) for a,b,v in E if a in pot}
        out.append((frozenset(pot),hermite(cyc,n)));left-=set(pot)
    return out
def parts(L):
    if not L:yield [];return
    for P in parts(L[1:]):
        yield [[L[0]]]+P
        for i in range(len(P)):yield P[:i]+[[L[0]]+P[i]]+P[i+1:]

PART={(a,b) for a,b in(('abcbcacbca','abcbcacbca'),('abcbcbabcbca','abcbcbcacbcbca'),('abcbcbcacbcbca','abcbcbacacacabcbca'),('abcbcbcbabcbcbca','abcbcbcacbcbca'))}
Lok=good
BD={}
def usable(S,S2,say=0):
    if not S:return True
    Tt=[p for p in S if p not in Lok]
    if S not in BD:BD[S]=build(S)
    X,why=BD[S]
    if len(Tt)>1 or any((p,q) not in PART for p in Tt for q in ['?']) and not any((p,q) in PART for p in Tt for q in S2):return False
    if X is None:
        if why=='imp':IMP.add(S)
        return why=='imp'
    free,base,arc,drop,seg=X
    if drop!=2*len(Tt):return False
    circ=comp(base,free);odd={}
    for c,_ in circ:
        n=sum(k for a,b,k in seg if a in c);u=len(c&arc);assert n%2==0 and u%2==0;odd[c]=(u//2+n//2+1)%2
    E=list(base);pick=lambda e:next((x for x in free if x[0]==e[0] and idx[x[1]]==e[1]),None)
    for p,q,a,b,v in XL:
        if p in S and (q is None or q in S2):
            h={'t':v[0],p:v[1]}
            if q:h['~'+q]=v[2]
            a1,b1=pick(a),pick(b)
            if a1 and b1:E.append((a1,b1,h))
    CC=comp(E,free)
    if any(not(g&arc) for g,f in CC):return False
    G=[(sum(o for c,o in odd.items() if c<=g)%2,f) for g,f in CC]
    if say:print(sorted(S),sorted(S2),'dropped',drop//2,[(len(g),o,f) for (g,_),(o,f) in zip(CC,G)])
    for P in parts(list(range(len(G)))):
        od=[sum(G[i][0] for i in J)%2 for J in P];fu=[any(G[i][1] for i in J) for J in P]
        if not any(od) and not(len(P)==1 and fu[0]):return False
        if any(o==0 and not f for o,f in zip(od,fu)):return False
    return True
SOLVED={fs(x) for x in(('abcbcbabcbcb','abcbabca'),('bcbabcbc','abcbabca'),('bcbcbcbcabcbca','abcbabca'))}
TRI=[({'bcbacacacabcbc','bcbcbcacabcbcbcb'},{'abcbcbabcbca'}),({'bcbacacabcbc','bcbcbcacabcbcbcb'},{'bcbacacabcbc'})]
B=[S for S in Ss if not usable(S,fs())];print('not usable alone',len(B))
for x,y in sorted(PART)+[('abcbcbacacabcbca',)*2]:print('pair side',usable(fs([x]),fs([y]),1))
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
        if S2<=N and not any(fs((a,b)) in SOLVED for a in S for b in S2) and not any(x<=U and y<=V for x,y in TRI for U,V in((S,S2),(S2,S))) and not usable(S,S2) and not usable(S2,S):F.append((S,S2))
le=lambda a,b:(a[0]<=b[0] and a[1]<=b[1]) or (a[0]<=b[1] and a[1]<=b[0])
F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
for x in F:
    if not any(le(y,x) for y in mn):mn.append(x)
th={fs(x.split()) for x in open(DIR+'in/exceptions.txt')}
print('states',len(F),'minimal',len(mn),'all single pairs',all(len(a)==len(b)==1 for a,b in mn),'imp',len(IMP),[(sorted(a),sorted(b)) for a,b in mn])
0 and pickle.dump((F,mn),open('states.pkl','wb'))
if 1:
    for p,q in sorted(PART):
        free,E,arc,drop,seg=build(fs([p]))[0];print('w via',p,[e for e in free if e not in arc])
