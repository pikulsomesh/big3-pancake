"""Groups with (ab)^4 = 1 in which (ab)^2 maps neither <b,c> nor <a,c> to itself: is there a quotient with |ab| = 4,
|bc| >= 3 in which it maps <b,c> to itself, and does a Hamilton cycle there lift? PAIR_LINES.md, section 11.
Usage: python3 quotients.py list.txt   (each line: order, then the images of 1..n under a, b, c, as list_groups.g writes)
Prints the number of cases, and for the lifts: index of the quotient, direct lift or not, and whether switching more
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
tot=Counter();lift=Counter();ex=[]
for line in open(sys.argv[1]):
    v=eval(line) if line.startswith('[') else None
    if v is None:
        f=line.replace('[',' ').replace(']',' ').replace(',',' ').split();n=int(f[0]);v=[list(map(int,f[1+i*n:1+(i+1)*n])) for i in range(3)]
    for order in ((0,1,2),(1,0,2)):
        t=[[x-1 for x in v[s]] for s in order];n=len(t[0])
        if orde(t,[0,1])!=4 or orde(t,[1,2])<3 or orde(t,[0,2])<3: continue
        h=shape(t)
        if h[2]: tot['settled' ]+=1;continue
        if h[3]: tot['aba in D']+=1;continue
        # also the other order may be settled
        t2=[t[1],t[0],t[2]];h2=shape(t2)
        if h2[2] or h2[3]: tot['settled after swapping a,b']+=1;continue
        x=act(t,0,[0,1,0,1,2,0,1,0,1]);best=0
        for j in range(h[1]):
            wx=[0,1,0,1,2,0,1,0,1];wy=[1,2]*j+[1]
            cl=quot(t,[(act(t,g,wx),act(t,g,wy)) for g in range(n)])
            q,pr=sub(t,cl)
            if len(q[0])<=8 : continue
            s=shape(q)
            if s[0]==4 and s[1]>=3 and len(q[0])>best:
                best=len(q[0]);Q=(q,pr)
        if not best: tot['open, no good quotient']+=1;ex.append((n,h[1],orde(t,[0,2])));continue
        tot['open, good quotient']+=1
        q,pr=Q;qO,qK=octs(q);O,K=octs(t);res=[]
        mp={O[g]:qO[pr[g]] for g in range(n)}
        for _ in range(6):
            S={o for o in range(qK) if random.random()<.5};c=greedy(q,qO,qK,S,cyc(q,qO,S)[0])
            if c>1: continue
            LS={o for o in range(K) if mp[o] in S};r,_i=cyc(t,O,LS);e=greedy(t,O,K,set(LS),r)
            res.append((r,e))
        if not res: lift['no cycle found below']+=1;continue
        lift[('index',n//best>12 and '>12' or n//best,'some direct lift' if any(r==1 for r,_ in res) else '', 'merging works' if any(e==1 for _,e in res) else 'merging stuck')]+=1
print(tot)
for k in sorted(lift,key=str): print(k,lift[k])
print(Counter(e[0] for e in ex).most_common(12), ex[:10])
