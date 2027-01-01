# Lemma G, item 10 and Theorem A of MIDDLE.md in PGL(2,p) / PSL(2,p): own geometry from group elements.
import random,sys
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); ps=[int(x) for x in sys.argv[3:]]
def isp(n): return n>1 and all(n%i for i in range(2,int(n**.5)+1))
stat=dict(groups=0,pure=0,mixed=0,multi=0,maxP=0,maxM=0,g0max=0,A=0); worstA=9e9; seen=set(); xs=[]
def run(p):
    global worstA
    inv=[0]+[pow(i,p-2,p) for i in range(1,p)]
    def nz(M):
        for t in M:
            if t: k=inv[t]; return tuple(x*k%p for x in M)
    def mul(A,B): return nz(((A[0]*B[0]+A[1]*B[2])%p,(A[0]*B[1]+A[1]*B[3])%p,(A[2]*B[0]+A[3]*B[2])%p,(A[2]*B[1]+A[3]*B[3])%p))
    I=(1,0,0,1)
    def rinv():
        while 1:
            x,y,z=[random.randrange(p) for _ in range(3)]
            if (x*x+y*z)%p: return nz((x,y,z,-x%p))
    def order(M):
        k,X=1,M
        while X!=I: X=mul(X,M); k+=1
        return k
    def isq(M): return pow((M[0]*M[3]-M[1]*M[2])%p,(p-1)//2,p)==1
    def sub(gens,lim):
        S={I}; fr=[I]
        while fr:
            nf=[]
            for x in fr:
                for g in gens:
                    y=mul(x,g)
                    if y not in S: S.add(y); nf.append(y)
            fr=nf
            if len(S)>lim: return None
        return S
    BI=random.random()<.93
    def ok(t): return not BI or not isq(t)
    a=rinv()
    while not ok(a): a=rinv()
    for _ in range(4000):
        b=rinv(); w=mul(b,a)
        if ok(b) and w!=I and mul(w,mul(w,w))==I: break
    else: return
    c=rinv()
    while not ok(c): c=rinv()
    if c in(a,b): return
    r=mul(c,b); m=order(r)
    if m<7 or not isp(m): return
    if mul(mul(a,c),I)==I or order(mul(a,c))==3: return
    R=[I]
    for i in range(m-1): R.append(mul(R[-1],r))
    D=set(R)|{mul(x,b) for x in R}
    if len([x for x in D if mul(a,mul(x,a)) in D])>1: return
    full=p*(p*p-1); S=sub([a,b,c],full//2+1)
    if S is None: n=full
    else: n=len(S)
    v=n//(2*m)
    if v%2==0: stat['A']+=1; assert 4*v>=m*m-1,(p,m,v); worstA=min(worstA,4*v/(m*m-1))
    if isq(a) or isq(b) or isq(c): return      # X must be bipartite: a, b, c outside PSL(2,p)
    if v%2: return
    stat['groups']+=1
    W={1:w,-1:mul(w,w)}
    ID={}
    def pt(g):
        k=min(mul(g,x) for x in D); return k
    P=[j for j in range(1,m) if mul(mul(mul(R[j],W[1]),mul(R[j],W[1])),mul(R[j],W[1]))==I]
    idx={x:i for i,x in enumerate(R)}
    def mixed(d):       # r^x w^-d r^x w^d r^y w^d = 1
        o={}
        for x in range(1,m):
            X=mul(mul(mul(R[x],W[-d]),mul(R[x],W[d])),I)   # X r^y w^d = 1 -> r^y = X^-1 w^-d ; r^-y = w^d X
            Y=mul(W[d],X)
            if Y in idx and idx[Y]!=0: o[x]=(-idx[Y])%m
        return o
    Ms={d:mixed(d) for d in(1,-1)}
    assert len(P)*(len(P)-1)<=m-1; stat['maxP']=max(stat['maxP'],len(P))
    for d in Ms: assert len(Ms[d])*(len(Ms[d])-1)<=m-1; stat['maxM']=max(stat['maxM'],len(Ms[d]))
    if Ms[1] or Ms[-1]:
        x,d=min((x,d) for d in Ms for x in Ms[d]); y=Ms[d][x]; al=(x,x,y); sg=(-d,d,d); kind='mixed'
    elif P:
        x=min((-q)%m for q in P); al=(x,)*3; sg=(-1,)*3; kind='pure'     # sign -: value m-q
        assert mul(mul(mul(R[x],W[-1]),mul(R[x],W[-1])),mul(R[x],W[-1]))==I
    else: return
    stat[kind]+=1
    g=I; pos=[]
    for k in range(3): pos.append(g); g=mul(mul(g,R[al[k]]),W[sg[k]])
    assert g==I
    deg={}; bands=[]
    for k in range(3):
        for j in range(1,al[k]):
            h=mul(pos[k],R[j]); e=(pt(mul(h,W[1])),pt(mul(h,W[-1]))); bands.append(e)
            for z in e: deg[z]=deg.get(z,0)+1
    par={z:z for z in deg}
    def f(z):
        while par[z]!=z: z=par[z]
        return z
    for u,z in bands:
        u,z=f(u),f(z); assert u!=z,'ring'; par[u]=z
    g0=sum(t-1 for t in deg.values())
    assert g0<=2*(x-1) and g0<=3*len(P)+2*len(Ms[1]),(p,m,x,g0)
    if kind=='pure': assert g0==0
    else: xs.append((m,x,g0))
    if g0: stat['multi']+=1
    stat['g0max']=max(stat['g0max'],g0)
for t in range(T): run(random.choice(ps))
print(stat,'least 4v/(m^2-1) = %.3f'%worstA); print('mixed (m,x,g0):',sorted(set(xs))[-25:])
