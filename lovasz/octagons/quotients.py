"""Groups with (ab)^4 = 1 in which (ab)^2 maps neither <b,c> nor <a,c> to itself: is there a quotient with |ab| = 4,
|bc| >= 3 in which it maps <b,c> to itself, and does a Hamilton cycle there lift? PAIR_LINES.md, section 11.
Usage: python3 quotients.py list.txt   (each line: order, then the images of 1..n under a, b, c, as list_groups.g writes)
Every triple counts once, whatever the order of a and b. Prints the numbers, and for the lifts: index of the quotient, direct lift or not, and whether switching more
octagons one at a time reached one cycle."""
import sys,random,time
from collections import Counter
random.seed(1)
def quot(t,pairs):
    n=len(t[0]);p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]];x=p[x]
        return x
    st=list(pairs)
    while st:
        x,y=st.pop();x=f(x);y=f(y)
        if x==y: continue
        # representatives keep congruence by pushing generators of whole merge via original tables
        p[y]=x
        for s in t: st.append((s[x],s[y]))
    return [f(x) for x in range(n)]
def act(t,x,w):
    for s in w:x=t[s][x]
    return x
def orde(t,w):
    x=0;k=0
    while 1:
        x=act(t,x,w);k+=1
        if x==0:return k
def sub(t,cl):
    R=sorted(set(cl));ix={r:i for i,r in enumerate(R)}
    return [[ix[cl[s[r]]] for r in R] for s in t],[ix[c] for c in cl]
def shape(t):
    m=orde(t,[1,2]);z=[0,1,0,1];x=act(t,0,z+[2]+z)
    D=set();y=0
    for _ in range(m): D.add(y);D.add(t[1][y]);y=act(t,y,[1,2])
    aba=act(t,0,[0,1,0])
    return orde(t,[0,1]),m,x in D,aba in D,D
def cyc(t,O,S):
    n=len(t[0]);id=[-1]*n;k=0
    for v in range(n):
        if id[v]<0:
            x=v;e=0
            while 1:
                id[x]=k
                x=t[2][x] if e else (t[0][x] if O[x] in S else t[1][x]);e^=1
                if x==v and e==0:break
            k+=1
    return k,id
def octs(t):
    n=len(t[0]);O=[-1]*n;k=0
    for v in range(n):
        if O[v]<0:
            x=v
            while O[x]<0: O[x]=k;y=t[0][x];O[y]=k;x=t[1][y]
            k+=1
    return O,k
def greedy(t,O,K,S,c):
    L=list(range(K));imp=True
    while imp and c>1:
        imp=False;random.shuffle(L)
        for o in L:
            S^={o};d=cyc(t,O,S)[0]
            if d<c:c=d;imp=True
            else:S^={o}
    return c
def quotient(t):   # the largest quotient with |ab| = 4, |bc| >= 3 in which (ab)^2 maps <b,c> to itself
    n=len(t[0]);best=0;Q=None;m=orde(t,[1,2])
    for j in range(m):
        wx=[0,1,0,1,2,0,1,0,1];wy=[1,2]*j+[1]
        q,pr=sub(t,quot(t,[(act(t,g,wx),act(t,g,wy)) for g in range(n)]))
        if len(q[0])<=8: continue
        s=shape(q)
        if s[0]==4 and s[1]>=3 and len(q[0])>best: best=len(q[0]);Q=(q,pr)
    return best,Q
tot=Counter();lift=Counter();seen=set()
for line in open(sys.argv[1]):
    if line in seen: continue
    seen.add(line)
    f=line.split();n=int(f[0]);v=[[int(x)-1 for x in f[1+i*n:1+(i+1)*n]] for i in range(3)]
    pair=[v,[v[1],v[0],v[2]]]        # exchanging a and b
    if orde(v,[0,1])!=4 or orde(v,[1,2])<3 or orde(v,[0,2])<3: continue
    if any(h[2] or h[3] for h in map(shape,pair)): tot['settled']+=1;continue
    best,Q,t=max(((*quotient(t),t) for t in pair),key=lambda x:x[0])
    if not best: tot['open, no good quotient']+=1;continue
    tot['open, good quotient']+=1
    q,pr=Q;qO,qK=octs(q);O,K=octs(t);res=[]
    mp={O[g]:qO[pr[g]] for g in range(n)}
    for _ in range(12):
        S={o for o in range(qK) if random.random()<.5};c=greedy(q,qO,qK,S,cyc(q,qO,S)[0])
        if c>1: continue
        LS={o for o in range(K) if mp[o] in S};r,_i=cyc(t,O,LS);res.append((r,greedy(t,O,K,set(LS),r)))
    if not res: lift['no cycle found in the quotient']+=1;continue
    lift[(n//best,'direct lift' if any(r==1 for r,_ in res) else 'no direct lift','merged' if any(e==1 for _,e in res) else 'stuck')]+=1
print(dict(tot))
for k in sorted(lift,key=str): print(k,lift[k])
