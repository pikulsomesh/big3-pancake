"""Tests for PEELING.md. Usage: check_peeling.py A5|L27|S5 SAMPLES, or A5|L27 petersen
Random irredundant generating sets S with at least three elements up to inverses. For each s in S let
H = <S minus s>, Gamma = graph of cosets. Reports how often the lifting theorems apply, and searches
the Cayley graph for a Hamilton cycle directly (rotation-extension), without using the theorems."""
import sys, random, itertools
from collections import Counter
random.seed(1)
def mul(p,q): return tuple(p[i] for i in q)
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def closure(gens,e):
    seen={e};st=[e]
    while st:
        x=st.pop()
        for s in gens:
            y=mul(x,s)
            if y not in seen: seen.add(y);st.append(y)
    return seen
def par(p): return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2
def hamcycle(adj,tries=400):
    """Posa rotations; returns a checked Hamilton cycle or None"""
    n=len(adj)
    if n<3: return None
    for _ in range(tries):
        path=[random.randrange(n)];pos={path[0]:0}
        for _ in range(60*n):
            v=path[-1];free=[w for w in adj[v] if w not in pos]
            if free:
                w=min(free,key=lambda w:(sum(x not in pos for x in adj[w]),random.random()))
                pos[w]=len(path);path.append(w)
            else:
                if len(path)==n and path[0] in adj[v]:
                    assert len(set(path))==n and all(path[i] in adj[path[i-1]] for i in range(n))
                    return path
                w=random.choice(list(adj[v]));i=pos[w]
                path[i+1:]=path[i+1:][::-1]
                for j in range(i+1,len(path)): pos[path[j]]=j
    return None
def nonham_exact(adj):
    """exhaustive search, for graphs with at most 30 vertices"""
    n=len(adj)
    def rec(v,vis,k):
        if k==n: return 0 in adj[v]
        return any(not vis>>w&1 and rec(w,vis|1<<w,k+1) for w in adj[v])
    return not rec(0,1,1)
def ends(adj,u):
    n=len(adj);A=[sum(1<<w for w in a) for a in adj];cur={1<<u:1<<u}
    for _ in range(n-1):
        nx={}
        for m,e in cur.items():
            while e:
                b=e&-e;e^=b;a=A[b.bit_length()-1]&~m
                while a:
                    c=a&-a;a^=c;nx[m|c]=nx.get(m|c,0)|c
        cur=nx
    return cur.get((1<<n)-1,0)
cache={}
def hstar(T,H,e):
    """'C' Hamilton-connected, 'L' laceable, '-' neither, '?' too large"""
    key=T
    if key not in cache:
        els=sorted(H);ix={h:i for i,h in enumerate(els)};n=len(els)
        if n>24: cache[key]='?'
        else:
            adj=[{ix[mul(h,t)] for t in T} for h in els];r=ends(adj,ix[e])
            col={ix[e]:0};st=[ix[e]];bip=True
            while st:
                v=st.pop()
                for w in adj[v]:
                    if w not in col: col[w]=1-col[v];st.append(w)
                    elif col[w]==col[v]: bip=False
            want=sum(1<<i for i in range(n) if (col[i] if bip else i!=ix[e]))
            cache[key]=('L' if bip else 'C') if r&want==want else '-'
    return cache[key]
name=sys.argv[1];N=sys.argv[2]
if name=='A5': gens=[(1,2,3,4,0),(1,2,0,3,4)]
elif name=='S5': gens=[(1,2,3,4,0),(1,0,2,3,4)]
elif name=='L27':
    P=[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)]
    def act(a,b,c,d):
        o=[]
        for x,y in P:
            u,v=(a*x+b*y)%7,(c*x+d*y)%7
            k=pow(u,-1,7) if u else pow(v,-1,7)
            o.append(P.index((u*k%7,v*k%7)))
        return tuple(o)
    gens=[act(1,1,0,1),act(0,-1,1,0)]
e=tuple(range(len(gens[0])));G=sorted(closure(gens,e));g=len(G);ix={x:i for i,x in enumerate(G)}
print(name,'order',g)

if N=='petersen':
    # H = S3 with an involution and a 3-cycle (a prism), s outside: look at cubic coset graphs
    inv2=[x for x in G if x!=e and mul(x,x)==e]; r=next(x for x in G if x!=e and mul(x,mul(x,x))==e)
    for a0 in inv2:
        H=closure([a0,r],e)
        if len(H)==6: break
    print('H is',hstar(frozenset((a0,r,inv(r))),H,e))
    out=Counter()
    for s in inv2:
        if s in H or len(closure([a0,r,s],e))<g: continue
        cos={};k=0
        for x in G:
            if x not in cos:
                for h in H: cos[mul(x,h)]=k
                k+=1
        ga=[set() for _ in range(k)]
        for x in G:
            if cos[x]!=cos[mul(x,s)]: ga[cos[x]].add(cos[mul(x,s)])
        gh=hamcycle(ga,100) is not None
        if not gh: assert nonham_exact(ga)
        S=[a0,r,inv(r),s]
        out[k,len(ga[0]),gh,hamcycle([{ix[mul(x,t)] for t in S} for x in G]) is not None]+=1
    print('(vertices, valency, coset graph hamiltonian, Cayley graph hamiltonian): count',dict(out)); sys.exit()
N=int(N)
stat=Counter();bad=Counter();gam={}
done=0
while done<N:
    T=random.sample([x for x in G if x!=e],3)
    if len({frozenset((x,inv(x))) for x in T})<3 or len(closure(T,e))<g: continue
    parts=[]
    for s in T:
        R=frozenset(x for t in T if t!=s for x in (t,inv(t)));H=closure(R,e)
        parts.append((s,R,H))
    if any(len(H)==g for _,_,H in parts): continue
    done+=1
    S={x for t in T for x in (t,inv(t))}
    adj=[{ix[mul(x,s)] for s in S} for x in G]
    ham=hamcycle(adj) is not None
    stat['hamilton cycle found' if ham else 'NOT FOUND']+=1
    applies=False;why=[]
    for s,R,H in parts:
        h=hstar(R,H,e)
        if h=='-' : assert len(R)<=2; why.append('H is not H*');continue
        if h=='?' : why.append('H too large to test');continue
        M=[m for m in H if mul(mul(inv(s),m),s) in H]
        cos={};reps=[]
        for x in G:
            if x not in cos:
                for k in H: cos[mul(x,k)]=len(reps)
                reps.append(x)
        q=len(reps);ga=[set() for _ in range(q)]
        for x in G:
            for t in (s,inv(s)):
                if cos[x]!=cos[mul(x,t)]: ga[cos[x]].add(cos[mul(x,t)]);ga[cos[mul(x,t)]].add(cos[x])
        gh=q==2 or hamcycle(ga,60) is not None
        if not gh:
            assert q<=30 and nonham_exact(ga)
            bad[(q,len(ga[0]),'Cayley graph hamiltonian' if ham else 'Cayley ?')]+=1;why.append('coset graph fails');continue
        if h=='C' and (mul(s,s)==e or len(M)>=3): applies=True
        elif h=='L' and any(par(m) for m in M) and all(par(x) for x in S): applies=True
        else: why.append('colours' if h=='L' else 'small overlap')
        if applies: assert ham;break
    stat['a theorem applies' if applies else 'no theorem: '+', '.join(sorted(set(why)))]+=1
print(done,'sets');
for k,v in sorted(stat.items()): print('  ',k,v)
print('coset graphs without Hamilton cycle (vertices, valency):',dict(bad))
