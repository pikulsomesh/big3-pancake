# (2,s,3) exceptional case, second gadget: hexagon graph Y, zigzag ring Z of length r=2|[a,x]|, A = connected, one cycle Z; toggle and walk
import random,sys,time
random.seed(4);T0=time.time()
def mul(p,q):return tuple(q[i] for i in p)
def perm(M,q):
    a,b,c,d=M;r=[]
    for x in range(q+1):
        s,t=(a,c) if x==q else ((a*x+b)%q,(c*x+d)%q);r.append(s*pow(t,-1,q)%q if t else q)
    return tuple(r)
def od(p):
    k=1;x=p;e=tuple(range(len(p)))
    while x!=e:x=mul(x,p);k+=1
    return k
seen=set()
while time.time()-T0<50:
    q=random.choice((11,13,17,19,23));A,B,C=[random.randrange(q) for _ in range(3)]
    if (A*A+B*C)%q==0:continue
    M=[random.randrange(q) for _ in range(4)]
    if (M[0]*M[3]-M[1]*M[2])%q==0:continue
    a=perm((A,B,C,-A%q),q);t=perm(M,q)
    if od(t)!=3:continue
    x=mul(a,t);s=od(x)
    if s%4!=2 or s<6:continue
    xi=tuple(sorted(range(q+1),key=lambda i:x[i]));k=od(mul(mul(a,x),mul(a,xi)))
    e=tuple(range(q+1));el=[e];ix={e:0};nb=[]
    for g in el:
        r=[]
        for h in (a,x,xi):
            y=mul(g,h)
            if y not in ix:ix[y]=len(el);el.append(y)
            r.append(ix[y])
        nb.append(r)
    N=len(el)
    if N%4 or (N,s,k) in seen:continue
    seen.add((N,s,k))
    H=[-1]*N;n=0   # hexagon of the edge g -> gx
    for i in range(N):
        if H[i]<0:
            y=i
            for _ in range(3):H[y]=n;y=nb[nb[y][1]][0]
            n+=1
    Y=[set() for _ in range(n)]
    for g in range(N):  # a-edge g-ga lies in hexagons of x-edges starting at g and ending at g
        u,w=H[g],H[nb[g][2]];Y[u].add(w);Y[w].add(u)
    # zigzag
    g=0;Z=[];tog=[]
    for i in range(2*k):
        h=nb[g][0];tog.append((g,h,0));z=1 if i%2==0 else 2;y=nb[h][z];tog.append((h,y,z));Z.append(H[h] if z==1 else H[y]);g=y
    if g!=0 or len(set(Z))!=2*k or any(len(Y[z]&set(Z))!=2 for z in Z):print(q,N,s,k,'ring not an induced cycle');continue
    # choose J independent outside Z with A/Z a tree: local search
    zs=set(Z);want=n//4;W=[i for i in range(n) if i not in zs]
    def grow(order):
        par=list(range(n))
        def f(i):
            while par[i]!=i:par[i]=par[par[i]];i=par[i]
            return i
        for z in Z:par[z]=Z[0]
        inA=[i in zs for i in range(n)];res=[]
        for w in order:
            R=[f(y) for y in Y[w] if inA[y]]
            if len(set(R))==len(R):
                inA[w]=True;res.append(w)
                for r in R:par[r]=w
        return res
    cur=[];t1=time.time();target=3*n//4-2*k
    while len(cur)<target and time.time()-t1<6:
        c=cur[:];random.shuffle(c);rest=W[:];random.shuffle(rest);new=grow([random.choice(W)]+[y for y in c]+rest) if 0 else grow(list(dict.fromkeys([random.choice(W)]+c+rest)))
        if len(new)>=len(cur):cur=new
    if len(cur)<target:print(q,N,s,k,'set A not found, short by',target-len(cur));continue
    inA=[i in zs for i in range(n)]
    for w in cur:inA[w]=True
    use=[[0,0,0] for _ in range(N)]
    for g in range(N):
        y=nb[g][1]
        if inA[H[g]]:use[g][1]^=1;use[y][2]^=1
        if inA[H[g]]!=inA[H[nb[g][2]]]:use[g][0]=1
    for u,w,z in tog:
        zz=0 if z==0 else 3-z;use[u][z]^=1;use[w][zz]^=1
    assert all(sum(u)==2 for u in use) and all(use[g][0]==use[nb[g][0]][0] and use[g][1]==use[nb[g][1]][2] for g in range(N))
    y=0;fr=-1;st=0
    while True:
        z=next(z for z in range(3) if use[y][z] and z!=fr);y=nb[y][z];fr=0 if z==0 else 3-z;st+=1
        if y==0:break
    print(q,N,'s',s,'k',k,'n',n,'HAMILTON CYCLE' if st==N else 'wrong %d'%st,flush=True)
