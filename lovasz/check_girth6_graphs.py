"""Theorem 2 of GIRTH6.md on random symmetric graphs, by local search over the hexagon choices.
Stops at two cycles if the graph is bipartite and at one if not.

Vertices are cosets of <r>, hexagons are cosets of <x, r>, links are given by c.
Kind Z6: r = 1, a Cayley graph. Kind D6: <x, r> dihedral of order 12, rc = cr.
Arguments: seed, seconds.
"""
import random,sys,time
from collections import Counter,deque
random.seed(int(sys.argv[1]));T=time.time();C=Counter();fails=[]
mul=lambda p,q:tuple(q[i] for i in p)
def group(gens,cap):
    e=tuple(range(len(gens[0])));S={e:0};L=[e]
    for g in L:
        for s in gens:
            k=mul(g,s)
            if k not in S:
                if len(L)>=cap:return None
                S[k]=len(L);L.append(k)
    return L
def order(p):
    e=tuple(range(len(p)));q=p;k=1
    while q!=e:q=mul(q,p);k+=1
    return k
def girth_ok(adj):  # vertex-transitive: girth from vertex 0, and count of 6-cycles at 0
    d={0:0};q=deque([0]);par={0:-1}
    while q:
        u=q.popleft()
        for v in adj[u]:
            if v not in d:d[v]=d[u]+1;par[v]=u;q.append(v)
            elif v!=par[u] and d[u]+d[v]+1<6:return False
    return True
def bipartite(adj):
    c={0:0};q=[0]
    for u in q:
        for v in adj[u]:
            if v not in c:c[v]=1-c[u];q.append(v)
            elif c[v]==c[u]:return False
    return True
def solve(n,hexs,cm,goal):
    N=6*n;best=None
    pos=[None]*N
    for h,H in enumerate(hexs):
        for i,v in enumerate(H):pos[v]=(h,i)
    def label(sig):
        lab=[-1]*N;c=0
        for u in range(N):
            if lab[u]>=0:continue
            v=u
            while lab[v]<0:
                lab[v]=c;h,i=pos[v];j=(i^1) if sig[h]==0 else ((i-1)%6 if i%2==0 else (i+1)%6)
                v=hexs[h][j];lab[v]=c;v=cm[v]
            c+=1
        return c,lab
    for rs in range(30):
        sig=[random.randrange(2) for _ in range(n)];c,lab=label(sig);stall=0
        while c>goal and stall<60*n:
            k=[h for h in range(n) if len({lab[v] for v in hexs[h]})>=2]
            k3=[h for h in k if len({lab[v] for v in hexs[h]})==3]
            h=random.choice(k3 or k);sig[h]^=1;c2,l2=label(sig)
            if c2<=c:
                stall=0 if c2<c else stall+1;c,lab=c2,l2
            else:sig[h]^=1;stall+=1
        best=c if best is None else min(best,c)
        if best<=goal:return best
    return best
def rp(d):
    p=list(range(d));random.shuffle(p);return tuple(p)
def invol(d,cent=None):
    while 1:
        p=rp(d);o=order(p)
        if o%2:continue
        q=p
        for _ in range(o//2-1):q=mul(q,p)
        return q
while time.time()-T<float(sys.argv[2]):
    d=random.choice((6,7,8,9,10,11,12));dih=random.random()<.5;e=tuple(range(d))
    x=rp(d);o=order(x)
    if o%6:continue
    y=x
    for _ in range(o//6-1):y=mul(y,x)
    x=y
    if dih:
        ok=False
        for _ in range(300):
            r=invol(d)
            if mul(mul(r,x),mul(r,x))==e and r!=e:ok=True;break
        if not ok:continue
        ok=False
        for _ in range(300):
            c=invol(d)
            if mul(c,r)==mul(r,c) and c!=r:ok=True;break
        if not ok:continue
    else:r=e;c=invol(d)
    L=group([x,c,r],900)
    if not L:continue
    K=group([x,r],12)
    if K is None or len(K)!=(12 if dih else 6):continue
    cos={};reps=[]
    for g in L:
        if g not in cos:
            cos[g]=len(reps);cos[mul(g,r)]=len(reps);reps.append(g)
    V=len(reps);cm=[cos[mul(g,c)] for g in reps];nx=[]
    if any(cm[i]==i for i in range(V)):continue
    seen=[0]*V;hexs=[]
    for g in reps:
        if seen[cos[g]]:continue
        H=[];q=g
        for _ in range(6):H.append(cos[q]);q=mul(q,x)
        if len(set(H))<6:break
        for v in H:seen[v]=1
        hexs.append(H)
    if len(hexs)*6!=V:continue
    adj=[set() for _ in range(V)]
    for H in hexs:
        for i in range(6):adj[H[i]].add(H[i-1]);adj[H[i-1]].add(H[i])
    for i in range(V):adj[i].add(cm[i])
    if any(len(a)!=3 for a in adj) or not girth_ok(adj):continue
    # orient test: does a parity map x->1,c->0 exist (Cayley case)?
    col={0:0};q=[0];par=True;nxt=[0]*V
    for H in hexs:
        for i in range(6):nxt[H[i]]=H[(i+1)%6]
    if not dih:
        for u in q:
            for v,p in((nxt[u],1),(cm[u],0)):
                if v not in col:col[v]=col[u]^p;q.append(v)
                elif col[v]!=col[u]^p:par=False
    goal=2 if bipartite(adj) else 1;b=solve(len(hexs),hexs,cm,goal);C[('bipartite' if goal==2 else 'not bipartite','D6' if dih else 'Z6','parity' if par and not dih else 'no parity' if not dih else '',b)]+=1
    C['max V']=max(C['max V'],V)
    if b>goal:fails.append((d,x,c,r,V,b))
for k,v in sorted(C.items(),key=str):print(k,v)
print('fails',fails[:3])
