# own state check for (5,9): side A=(5,9) with S, side B=(9,5) with S2
import sys,itertools,collections,functools
from math import gcd
SRC=open('l59.py').read();fs=frozenset
D0='/root/chk/o59/data/';RD=lambda f:[x.rstrip('\n').split('\t') for x in open(D0+f) if x.strip() and x[0]!='#']
GOOD=set('abcbcacbca,abcbcbcbcacbcbcbca,bcbcacbcbc,abcbcbcacbcbca,bcbcbcabacbcbcbc,abcbcbcbcabacbcbcbca,abcbcabacbca,abcbcbcabacbcbca'.split(','))
class Side:
    def __init__(s,K,W):
        sys.argv=['x',K];g={};exec(SRC,g);s.g=g;dm,el,inv,D,l,m=[g[k] for k in('dm','el','inv','D','l','m')];s.l=l;s.m=m;s.DL=['bc'*i+b for i in range(m) for b in('','b')];s.nm={dm(d):i for i,d in enumerate(s.DL)}
        s.tau,P=g['getP']();seen,orb=g['orbits'](P);s.sg={};s.inverse=set();s.W=W
        for p in W:
            o=orb[seen[el(p)]]
            if any(len(x)>1 for x in o.values()):s.inverse.add(p);continue
            s0=next(iter(o[el(p)]))
            for x,z in o.items():s.sg[x]=(p,next(iter(z))*s0)
        R={('x',dm(e)) for e in('','b','c','cb')}|{('y',dm(e)) for e in('','b')};s.R=R
        s.ex=[(z,d) for z in'xy' for d in D if (z,d) not in R];s.walk={}
        for z,d in s.ex:
            w=('a' if z=='y' else '')+d;L=[]
            for _ in range(l+1):w+='a';L.append(s.hits(w));w+='c'
            s.walk[z,d]=L
        s.own={z:s.hits('a' if z=='y' else '') for z in'xy'};s.memo={}
    def hits(s,w0):
        H=set();g=s.g
        for be in('','a'):
            for e in g['D']:
                w=w0+g['inv'](e)+be
                if len(w)%2:continue
                x=g['el'](w)
                if x in s.tau:H.add((None,s.tau[x],'xy'[be=='a'],e))
                elif x in s.sg:H.add((s.sg[x][0],s.sg[x][1],'xy'[be=='a'],e))
        return H
    def build(s,S):
        if S in s.memo:return s.memo[S]
        s.memo[S]=r=s._b(S);return r
    def _b(s,S):
        sel=lambda H:{x for x in H if x[0] is None or x[0] in S};dm=s.g['dm']
        if S&s.inverse:return None,'inverse'
        for z in'xy':
            if {(x[1],x[2]) for x in sel(s.own[z])}!={(0,z)}:return None,'eq'
        hit={};
        for e in s.ex:
            h=sel(s.walk[e][0])
            if len({(x[2],x[3]) for x in h})>1:return None,'two'
            if h:hit[e]=h
        free=[e for e in s.ex if e not in hit];E=[];arc=set();drop=0;seg=[]
        for e in s.ex:
            if e in hit and (e[0],dm(e[1],'b')) in hit:return None,'three'
        for e in free:
            f=(e[0],dm(e[1],'b'))
            if f in s.R:return None,'ring'
            if f in free:E.append((e,f,{}));arc|={e,f}
            else:
                drop+=1
                for q,v,z2,e2 in hit[f]:
                    h=(z2,dm(e2,'b'))
                    if h not in free:return None,'imp'
                    E.append((e,h,{('t' if q is None else q):v}))
        for e in free:
            for k in range(1,s.l):
                h=sel(s.walk[e][k])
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
def hermite(vs,n):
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
    g=0
    for r in R:g=gcd(g,r[0])
    return g==1
def comp(E,nodes):
    G=['t']+sorted({k for e in E for k in e[2]}-{'t'});n=len(G);E=[(a,b,tuple(h.get(k,0) for k in G)) for a,b,h in E];left=set(nodes);out=[]
    while left:
        r=min(left);pot={r:(0,)*n};ch=True
        while ch:
            ch=False
            for a,b,v in E:
                if a in pot and b not in pot:pot[b]=tuple(x+y for x,y in zip(pot[a],v));ch=True
                elif b in pot and a not in pot:pot[a]=tuple(x-y for x,y in zip(pot[b],v));ch=True
        out.append((fs(pot),hermite({tuple(x+y-w for x,y,w in zip(pot[a],v,pot[b])) for a,b,v in E if a in pot},n)));left-=set(pot)
    return out
def parts(L):
    if not L:yield [];return
    for P in parts(L[1:]):
        yield [[L[0]]]+P
        for i in range(len(P)):yield P[:i]+[[L[0]]+P[i]]+P[i+1:]
def why(X,S,S2,LK,maxd):
    if not S:return ''
    B,w=X.build(S)
    if B is None:return '' if w=='imp' else w
    free,base,arc,drop,seg=B
    if drop and (not maxd or drop!=2):return 'drop'
    if drop and any((lambda b:b is None or b[3])(X.build(fs([p]))[0]) and p not in GOOD for p in S):return 'M1'
    circ=comp(base,free);odd={}
    for c,_ in circ:
        n=sum(k for a,b,k in seg if a in c);u=len(c&arc);assert n%2==0 and u%2==0;odd[c]=(u//2+n//2+1)%2
    nd=lambda f:(f[0],X.g['dm'](X.DL[f[1]]));E=list(base)
    for p,q,a,b,h in LK:
        if p<=S and q<=S2 and nd(a) in free and nd(b) in free:E.append((nd(a),nd(b),h))
    CC=comp(E,free)
    if any(not(g&arc) for g,f in CC):return 'no arc'
    G=[(sum(o for c,o in odd.items() if c<=g)%2,f) for g,f in CC]
    for P in parts(list(range(len(G)))):
        od=[sum(G[i][0] for i in J)%2 for J in P];fu=[any(G[i][1] for i in J) for J in P]
        if not any(od) and not(len(P)==1 and fu[0]):return 'parity'
        if any(o==0 and not f for o,f in zip(od,fu)):return 'parity'
    return ''
op=lambda f:[x[0] for x in RD(f) if x[1].startswith('open')]
W1,W2=op('W_5_9.v'),op('W_9_5.v');A,B=Side('59',W1),Side('95',W2)
f=lambda q:(q[0],int(q[1:]));LK={'1':[],'2':[]}
for x in open(D0+'links_5_9.in'):
    y=x.rstrip('\n').split('|');LK[y[0]].append((fs(y[1].split(';')),fs(q for q in y[2].split(';') if q),f(y[3]),f(y[4]),eval(y[5])))
def cl(W,ok):
    out=[fs()];lay=[fs()]
    while lay:
        lay=list({C|{w} for C in lay for w in W if w not in C and all(ok(x,w) for x in C)});out+=lay
    return out
