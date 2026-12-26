"""Lemmas of GIRTH6.md, sections 4 to 6, on random systems with no symmetry.

n hexagons, a random perfect matching (links) on their 6n vertices. Works over GF(2^16),
with random field elements in place of the variables t_h. Arguments: seed, seconds.
"""
import random,sys,itertools
from collections import Counter
P=0x1100B;EXP=[0]*131070;LOG=[0]*65536;x=1
for i in range(65535):
    EXP[i]=x;LOG[x]=i;x<<=1
    if x>>16:x^=P
for i in range(65535,131070):EXP[i]=EXP[i-65535]
def mul(a,b):return EXP[LOG[a]+LOG[b]] if a and b else 0
def inv(a):return EXP[65535-LOG[a]]
def rref(M,nc):
    M=[r[:] for r in M];piv=[];r=0
    for c in range(nc):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];iv=inv(M[r][c]);M[r]=[mul(iv,v) for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                k=M[i][c];M[i]=[a^mul(k,b) for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    return M[:r],piv
rank=lambda M:len(rref(M,len(M[0]))[1]) if M else 0
def null(M,nc):
    R,piv=rref(M,nc);out=[]
    for f in range(nc):
        if f in piv:continue
        v=[0]*nc;v[f]=1
        for r,c in zip(R,piv):v[c]=r[f]
        out.append(v)
    return out
def s(t,p,q,r):return [mul(t,p)^q,mul(t,p)^r,mul(t,q)^r,mul(t,q)^p,mul(t,r)^p,mul(t,r)^q]
def N(n,ed,t):
    rows=[]
    for h in range(n):
        for v in ([1]*6,s(t[h],1,0,0),s(t[h],0,1,0)):
            r=[0]*(3*n)
            for i in range(6):r[ed[6*h+i]]^=v[i]
            rows.append(r)
    return null(rows,3*n)
def cycles(n,mate,sig):
    seen=[0]*(6*n);c=0
    for u in range(6*n):
        if seen[u]:continue
        c+=1;v=u
        while not seen[v]:
            seen[v]=1;h,i=divmod(v,6)
            j=(i^1) if sig[h]==0 else ((i-1)%6 if i%2==0 else (i+1)%6)
            v=6*h+j;seen[v]=1;v=mate[v]
    return c
rt=lambda:random.randrange(2,65536)
par=lambda a,b:mul(a[0],b[1])==mul(a[1],b[0])
def analyse(n,mate):
    ed=[0]*(6*n);k=0
    for u in range(6*n):
        if u<mate[u]:ed[u]=ed[mate[u]]=k;k+=1
    t=[rt() for _ in range(n)];B=N(n,ed,t);kap=len(B)
    mn=min(cycles(n,mate,sg) for sg in itertools.product((0,1),repeat=n))
    if mn!=kap:                       # unlucky field values? redraw; a real failure persists
        global REDRAW;REDRAW+=1
        for _ in range(4):
            t=[rt() for _ in range(n)];B=N(n,ed,t);kap=len(B)
            if kap==mn:break
    assert mn==kap,(mn,kap,mate)
    z=lambda f,h:(f[ed[6*h+2]]^f[ed[6*h+3]],f[ed[6*h]]^f[ed[6*h+1]])
    def ws(B):
        o=[]
        for h in range(n):
            nz=[z(f,h) for f in B if any(z(f,h))]
            assert all(par(nz[0],v) for v in nz)
            o.append(nz[0] if nz else None)
        return o
    w=ws(B)
    if kap<2 or None in w:return kap,None
    lab=list(range(n));dep=set()
    for h in range(n):
        t2=t[:];t2[h]=rt();w2=ws(N(n,ed,t2))
        for k in range(n):
            if not par(w[k],w2[k]):dep.add((h,k))
    assert all((k,h) in dep for h,k in dep) and all((h,h) not in dep for h in range(n))
    for _ in range(n):
        for h,k in dep:
            m=min(lab[h],lab[k]);lab[h]=lab[k]=m
    bl=[[h for h in range(n) if lab[h]==l] for l in sorted(set(lab))];b=len(bl)
    # Z_D spans, full vectors f restricted to V_D as coordinates in j^perp/j: use f_i+f_6, i<5
    Ms=[]
    for D in bl:
        vs=[]
        for _ in range(4*len(D)+3):
            t2=[rt() for _ in t]          # change everything, also outside D
            BB=N(n,ed,t2);assert len(BB)==kap
            f=next(f for f in BB if any(z(f,D[0])))
            v=[0]*(5*n)
            for h in D:
                for i in range(5):v[5*h+i]=f[ed[6*h+i]]^f[ed[6*h+5]]
            vs.append(v)
        R,_=rref(vs,5*n);assert len(R)==2*len(D),('Z',len(R),len(D))
        Ms.append(R)
    M=[v for R in Ms for v in R]
    inc=[[1 if ed[6*h+i]==e else 0 for h in range(n) for i in range(6)] for e in range(3*n)]
    # Lambda = even functions on edges
    C=null([[sum(ed[6*h+i]==e for i in range(6))&1 for e in range(3*n)] for h in range(n)],3*n)
    La=[[f[ed[6*h+i]]^f[ed[6*h+5]] for h in range(n) for i in range(5)] for f in C]
    rl=rank(La);assert rl==2*n
    d=len(M)-(len(M)+rl-rank(M+La))
    assert d==b-kap+1,('codim',d,b,kap)
    # cut inequality over all colourings of the blocks
    E=[(u//6,mate[u]//6) for u in range(6*n) if u<mate[u]]
    for col in itertools.product((0,1),repeat=b):
        c=[0]*n
        for D,x in zip(bl,col):
            for h in D:c[h]=x
        comp=list(range(n))
        def fd(a):
            while comp[a]!=a:a=comp[a]
            return a
        cut=0
        for p,q in E:
            if c[p]!=c[q]:cut+=1
            else:comp[fd(p)]=fd(q)
        assert cut/2-len({fd(a) for a in range(n)})<=b-kap+1e-9,('cut',cut,b,kap)
    col={0:0};q=[0];bip=True
    for u in q:
        h,i=divmod(u,6)
        for v in (6*h+(i+1)%6,6*h+(i-1)%6,mate[u]):
            if v not in col:col[v]=1-col[u];q.append(v)
            elif col[v]==col[u]:bip=False
    if b==1:assert kap==2 and bip,('one block',kap,mate)      # Lemma 6
    return kap,tuple(sorted(map(len,bl))),'bipartite' if bip else 'not bipartite'
def trails(n):
    # start from closed trails; hexagons are triples inside clusters of four trails, clusters overlapping in one trail
    nc=random.choice((1,2,2));v=3*nc+1;pos=[[] for _ in range(v)]
    for h in range(n):
        c=random.randrange(nc)
        for i,x in enumerate(random.sample(range(3*c,3*c+4),3)):
            u=(6*h+2*i,6*h+2*i+1);pos[x].insert(random.randint(0,len(pos[x])),u if random.random()<.5 else u[::-1])
    mate=[0]*(6*n)
    for T in pos:
        for a,b in zip(T,T[1:]+T[:1]):mate[a[1]]=b[0];mate[b[0]]=a[1]
    return mate
def conn(n,mate):
    S={0};q=[0]
    while q:
        h=q.pop()
        for i in range(6):
            k=mate[6*h+i]//6
            if k not in S:S.add(k);q.append(k)
    return len(S)==n
def rnd(n,loc):
    fr=list(range(6*n));mate=[0]*(6*n)
    while fr:
        u=fr.pop(0)
        c=[v for v in fr if abs(v//6-u//6)<=1] if random.random()<loc else fr
        if random.random()<loc and any(abs(v-u)<=3 for v in fr):c=[v for v in fr if abs(v-u)<=3]
        v=random.choice(c or fr);fr.remove(v);mate[u]=v;mate[v]=u
    return mate
REDRAW=0
random.seed(int(sys.argv[1]));import time;T=time.time();C=Counter()
while time.time()-T<float(sys.argv[2]):
    n=random.randint(2,6);m=trails(n) if random.random()<.7 else rnd(n,random.choice((.5,.8,.95)))
    if conn(n,m):C[analyse(n,m)]+=1
for k,v in sorted(C.items(),key=str):print(k,v)
print('redraws',REDRAW)
