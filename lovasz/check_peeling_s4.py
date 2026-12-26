"""Every generating set of S4 (up to conjugation, minimal, plus one even element if all are odd):
is the Cayley graph Hamilton-connected, or laceable if bipartite? Takes about two minutes."""
import itertools,sys
sys.setrecursionlimit(10000)
def mul(p,q): return tuple(p[i] for i in q)  # (pq)(x)=p(q(x))
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def par(p): return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2
def ends(adj,u):
    """all v joined to u by a Hamilton path: subset DP (n<=24)"""
    n=len(adj);full=(1<<n)-1
    cur={(1<<u):1<<u}
    for _ in range(n-1):
        nx={}
        for m,e in cur.items():
            x=e
            while x:
                b=x&-x;x^=b;v=b.bit_length()-1
                a=adj[v]&~m
                while a:
                    c=a&-a;a^=c
                    nx[m|c]=nx.get(m|c,0)|c
        cur=nx
    return cur.get(full,0)
def test(n,gens):
    els=list(itertools.permutations(range(n)));ix={p:i for i,p in enumerate(els)}
    S=set(gens)|{inv(g) for g in gens}
    seen={els[0]};st=[els[0]]
    while st:
        x=st.pop()
        for s in S:
            y=mul(x,s)
            if y not in seen: seen.add(y);st.append(y)
    if len(seen)<len(els): return None
    adj=[sum(1<<ix[mul(p,s)] for s in S) for p in els]
    e=ends(adj,0); bip=all(par(s) for s in S)
    want=sum(1<<i for i,p in enumerate(els) if (par(p) if bip else i))
    return bip,len(S),e&want==want
# every generating set of S4: minimal ones, and odd minimal ones plus one even element
E=list(itertools.permutations(range(4)))
def canon(S): return min(tuple(sorted(mul(mul(h,s),inv(h)) for s in S)) for h in E)

def test_gen(g):
    seen={E[0]};st=[E[0]]
    while st:
        x=st.pop()
        for s in g:
            y=mul(x,s)
            if y not in seen: seen.add(y);st.append(y)
    return len(seen)==24
two=[g for g in itertools.combinations(E[1:],2) if test_gen(g)]
three=[g for g in itertools.combinations(E[1:],3) if test_gen(g) and not any(test_gen(h) for h in itertools.combinations(g,2))]
todo=set()
for g in two+three:
    S=frozenset(g)|{inv(x) for x in g}; todo.add(canon(S))
    if all(par(x) for x in g):
        for e in E[1:]:
            if not par(e): todo.add(canon(S|{e,inv(e)}))
print(len(todo),"sets up to conjugation",flush=True)
r={}
for S in sorted(todo,key=len):
    t=test(4,S); r[t]=r.get(t,0)+1
print(r)
