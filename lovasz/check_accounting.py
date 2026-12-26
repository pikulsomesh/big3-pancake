# tests on real hypergraphs from groups: accounting identity (3), size bounds on f, and cut bound, for random partitions
import random,itertools
def mul(x,y):return tuple(y[i] for i in x)
def grp(gs,cap):
    n=len(gs[0]);e=[tuple(range(n))];ix={e[0]:0};nb=[]
    for g in e:
        r=[]
        for s in gs:
            h=mul(g,s)
            if h not in ix:
                if len(e)>=cap:return None
                ix[h]=len(e);e.append(h)
            r.append(ix[h])
        nb.append(r)
    return nb
def hyp(nb):
    N=len(nb);D=[-1]*N;v=0
    for i in range(N):
        if D[i]<0:
            x=i
            while D[x]<0:
                D[x]=v;x=nb[x][1];D[x]=v;x=nb[x][2]
            v+=1
    E=[];seen=set()
    for i in range(N):
        if i not in seen:
            t=[];x=i
            for _ in range(3):
                seen.add(x);t.append(D[x]);x=nb[x][1];seen.add(x);x=nb[x][0]
            E.append(tuple(t))
    return v,N//v//2,E
random.seed(5);cnt=0;ds={}
invs={n:[p for p in itertools.permutations(range(n)) if all(p[p[i]]==i for i in range(n)) and p!=tuple(range(n))] for n in (5,6)}
for trial in range(400):
    n=random.choice((5,6));a,b,c=(random.choice(invs[n]) for _ in range(3))
    ab=mul(a,b)
    if a==b or mul(ab,mul(ab,ab))!=tuple(range(n)) or c in(a,b):continue
    nb=grp((a,b,c),2000)
    v,m,E=hyp(nb)
    if v<4:continue
    G=[set() for _ in range(v)]
    for t in E:
        for x in t:G[x]|=set(t)-{x}
    d=len(G[0]);mu=2*m//d;ds[d]=ds.get(d,0)+1
    for _ in range(60):
        p=random.randint(max(2,v//3),v);lab=[random.randrange(p) for _ in range(v)]
        P={}
        for i,l in enumerate(lab):P.setdefault(l,[]).append(i)
        q=dict.fromkeys(P,0);e1=dict(q);t=dict(q);l=dict(q)
        for h in E:
            L=[lab[x] for x in h];s=set(L)
            if len(s)==1:e1[L[0]]+=1
            elif len(s)==3:
                for x in L:t[x]+=1
            else:
                for x in s:
                    if L.count(x)==2:q[x]+=1
                    else:l[x]+=1
        assert sum(q.values())==sum(l.values())
        tot=0
        for X,vs in P.items():
            k=len(vs);assert m*k==2*q[X]+3*e1[X]+t[X]+l[X]
            f=-t[X] if k==1 else m*(2*k-2)-3*q[X]-3*e1[X]-t[X];tot+=f
            assert q[X]+3*e1[X]<=mu*k*(k-1)/2
            if d>=6 and k>1:
                if k==2:assert f>=-q[X]>=-m/3-1e-9
                if k==3:assert f>=max(0,m-q[X],(t[X]-m)/2)-1e-9
                if k>=4:assert f>=t[X]/2
        s=sum(len(x)==1 for x in P.values())
        assert m*(s-sum(len(x)-2 for x in P.values() if len(x)>1))+tot==0
        if d>=6:
            X=set(random.sample(range(v),random.randint(3,v-3))) if v>=6 else None
            if X:assert sum(0<sum(x in X for x in h)<3 for h in E)>=2*m
    cnt+=1
print('groups',cnt,'by d',sorted(ds.items()),'all assertions hold')
