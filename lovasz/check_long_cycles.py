"""Polygons with 2k sides in place of hexagons, see GIRTH_OTHER.md, section 4.

check_long_cycles.py local             all pairings of the ends of one 2k-gon, k = 2..5:
                                       best number of cycles over the two matchings
check_long_cycles.py seed seconds k    random Cay(<x,c>; x,c), |x| = 2k, every vertex on exactly
                                       one shortest cycle, of length 2k; local search
"""
import sys
def pairings(L):
    if not L:yield [];return
    a=L[0]
    for i in range(1,len(L)):
        for r in pairings(L[1:i]+L[i+1:]):yield [(a,L[i])]+r
def cyc(m,p,n):
    s=set();c=0
    for u in range(n):
        if u in s:continue
        c+=1;v=u
        while v not in s:s.add(v);v=m[v];s.add(v);v=p[v]
    return c
def local():
    for k in(2,3,4,5):
        n=2*k;a=[i^1 for i in range(n)];b=[(i-1)%n if i%2==0 else (i+1)%n for i in range(n)]
        from collections import Counter
        C=Counter()
        for P in pairings(list(range(n))):
            m=[0]*n
            for x,y in P:m[x]=y;m[y]=x
            bp=all((x+y)%2 for x,y in P)
            C[min(cyc(m,a,n),cyc(m,b,n)),'bip' if bp else 'nonbip']+=1
        print(n,sorted(C.items()))
if sys.argv[1:]==['local']:
    local();sys.exit()
import random,sys,time
from collections import Counter,deque
K=int(sys.argv[3]);G2=2*K;random.seed(int(sys.argv[1]));T=time.time();C=Counter();fails=[]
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
def girth_ok(adj):
    S={(v,0):1 for v in adj[0]}
    for l in range(1,G2+1):
        c=sum(m for (a,b),m in S.items() if a==0)
        if c:return l==G2 and c==2
        Q={}
        for (a,b),m in S.items():
            for w in adj[a]:
                if w!=b:Q[w,a]=Q.get((w,a),0)+m
        S=Q
def bip(adj):
    c={0:0};q=[0]
    for u in q:
        for v in adj[u]:
            if v not in c:c[v]=1-c[u];q.append(v)
            elif c[v]==c[u]:return False
    return True
def solve(n,hexs,cm,goal):
    N=G2*n;best=None
    pos=[None]*N
    for h,H in enumerate(hexs):
        for i,v in enumerate(H):pos[v]=(h,i)
    def label(sig):
        lab=[-1]*N;c=0
        for u in range(N):
            if lab[u]>=0:continue
            v=u
            while lab[v]<0:
                lab[v]=c;h,i=pos[v];j=(i^1) if sig[h]==0 else ((i-1)%G2 if i%2==0 else (i+1)%G2)
                v=hexs[h][j];lab[v]=c;v=cm[v]
            c+=1
        return c,lab
    for rs in range(8):
        sig=[random.randrange(2) for _ in range(n)];c,lab=label(sig);stall=0
        while c>goal and stall<60*n:
            k=[h for h in range(n) if len({lab[v] for v in hexs[h]})>=2]
            mx=max(len({lab[v] for v in hexs[h]}) for h in k);k3=[h for h in k if len({lab[v] for v in hexs[h]})==mx]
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
    d=random.choice(range(max(6,G2-3),G2+5));dih=False;e=tuple(range(d))
    x=rp(d);o=order(x)
    if o%G2:continue
    y=x
    for _ in range(o//G2-1):y=mul(y,x)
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
    L=group([x,c,r],2600)
    if not L:continue
    K=group([x,r],G2)
    if K is None or len(K)!=G2:continue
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
        for _ in range(G2):H.append(cos[q]);q=mul(q,x)
        if len(set(H))<G2:break
        for v in H:seen[v]=1
        hexs.append(H)
    if len(hexs)*G2!=V:continue
    adj=[set() for _ in range(V)]
    for H in hexs:
        for i in range(G2):adj[H[i]].add(H[i-1]);adj[H[i-1]].add(H[i])
    for i in range(V):adj[i].add(cm[i])
    if any(len(a)!=3 for a in adj) or not girth_ok(adj):continue
    # orient test: does a parity map x->1,c->0 exist (Cayley case)?
    col={0:0};q=[0];par=True;nxt=[0]*V
    for H in hexs:
        for i in range(G2):nxt[H[i]]=H[(i+1)%G2]
    if not dih:
        for u in q:
            for v,p in((nxt[u],1),(cm[u],0)):
                if v not in col:col[v]=col[u]^p;q.append(v)
                elif col[v]!=col[u]^p:par=False
    B=bip(adj);b=solve(len(hexs),hexs,cm,1);C[('bip' if B else 'NONBIP','D6' if dih else 'Z6','parity' if par and not dih else 'no parity' if not dih else '',b)]+=1
    C['max V']=max(C['max V'],V)
    if b>(2 if B else 1):fails.append((d,x,c,r,V,b))
for k,v in sorted(C.items(),key=str):print(k,v)

