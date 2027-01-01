"""Walks the 2-factors of PAIR_LINES.md in the groups that octagons/pair_lines.g writes.
Needs networkx. Usage: python3 check_pair_lines.py groups.txt
Output: |bc|, K, (|G|, blocks, neighbours of a block, octagons between two neighbours, |ac|, -), cycles in 3 tries.
If aba commutes with c and the number of blocks is odd, a second list for the 8-cycle of section 5;
if (ab)^2 only inverts (bc)^2, the same for the 16-cycle of section 6.
"none" means that no such cycle at the block fits the matching.
For an odd number of blocks, a last list for the ring of section 7, and whether the relations have an even
number of letters b, c ("even bc") or the Cayley graph is bipartite.
Then a list for the two parallel octagons of section 8, where they exist."""
import sys,ast,random,networkx as nx
from collections import Counter
random.seed(5)
def group(A):
    n=len(A[0]);gens=[tuple(x-1 for x in g) for g in A]
    e=tuple(range(n));idx={e:0};L=[e];tab=[[],[],[]]
    i=0
    while i<len(L):
        x=L[i]
        for s in range(3):
            y=tuple(gens[s][t] for t in x) # x then gen: right mult
            if y not in idx: idx[y]=len(L);L.append(y)
            tab[s].append(idx[y])
        i+=1
    return tab
def comp(tab,ss,N,extra=None):
    id=[-1]*N;k=0
    for v in range(N):
        if id[v]<0:
            st=[v];id[v]=k
            while st:
                x=st.pop()
                for s in ss:
                    y=s[x]
                    if id[y]<0:id[y]=k;st.append(y)
            k+=1
    return id,k
def walk(N,nb):
    seen=[0]*N;k=0
    for v in range(N):
        if not seen[v]:
            k+=1;p=None;x=v
            while not seen[x]:
                seen[x]=1
                y=nb[x][0] if nb[x][0]!=p else nb[x][1]
                p,x=x,y
    return k
def cell(N,n,a,b,c,E,O,S):
    r=random.randrange(n);mate={}
    for u,v in nx.max_weight_matching(S.subgraph(set(S)-{r}),maxcardinality=True): mate[u]=v;mate[v]=u
    if len(mate)!=n-1: return 'nopm'
    def path(x):
        C=[x]
        while 1:
            for s in (c,a,b,a): C.append(s[C[-1]])
            if C[-1]==x: return C[:-1]
    X=[]
    for x in range(N):
        if E[x]==r:
            C=path(x);Q={E[y] for y in C}-{r}
            if len(Q)>1 and not any(mate[q] in Q for q in Q): X.append(C)
    if not X: return 'none'
    C=random.choice(X);l=len(C);assert len(set(C))==l
    uf=nx.utils.UnionFind(S.nodes);uf.union(r,*(E[y] for y in C));T=[]
    ed=list(S.edges);random.shuffle(ed)
    for u,v in list(mate.items())+ed:
        if uf[u]!=uf[v]: uf.union(u,v);T.append((u,v))
    sw=set(random.choice([O[x] for x in range(N) if (E[x],E[a[x]])==(u,v)]) for u,v in T)
    nb=[{c[v],a[v] if O[v] in sw else b[v]} for v in range(N)]
    for i in range(l): nb[C[i]]^={C[i-1],C[(i+1)%l]}   # leave out one edge of the closed path, use the other
    return walk(N,[sorted(x) for x in nb])
def near(S,r):
    mate={r:r}
    H=S.subgraph(set(S)-{r}).copy()
    for e in H.edges: H.edges[e]['weight']=random.random()
    for u,v in nx.max_weight_matching(H,maxcardinality=True): mate[u]=v;mate[v]=u
    assert len(mate)==len(S)
    return mate
def ring(N,a,b,c,E,O,S):
    r=random.choice(list(S));w=random.choice(list(S[r]));m=near(S,r);k=near(S,w);C=[r]
    while C[-1]!=w: C.append(k[C[-1]]);C.append(m[C[-1]])
    assert len(set(C))==len(C) and len(C)%2==1
    T=[(C[i-1],C[i]) for i in range(len(C))]
    uf=nx.utils.UnionFind(S.nodes);uf.union(*C)
    ed=list(S.edges);random.shuffle(ed)
    for u,v in list(m.items())+ed:
        if uf[u]!=uf[v]: uf.union(u,v);T.append((u,v))
    sw=set(random.choice([O[x] for x in range(N) if (E[x],E[a[x]])==(u,v)]) for u,v in T)
    return walk(N,[(c[v],a[v] if O[v] in sw else b[v]) for v in range(N)])
def double(N,m,a,b,c,z,E,O,S):   # section 8: two parallel octagons with the partner octagon between them on one line
    def pw(x,i):
        for _ in range(i): x=c[b[x]]
        return x
    one=[pw(0,i) for i in range(m)];pos={x:i for i,x in enumerate(one)}
    def word(x,w):
        for g in w: x=g[x]
        return x
    k=pos[z[c[b[z[0]]]]]
    good=[s for s in range(1,m) if a[pw(a[0],s)] in pos and k*s%m==s]
    res=[]
    for t in range(60):
        r=random.choice(list(S));M=near(S,r);y=random.choice([x for x in range(N) if E[a[x]]==r])
        Q=[(q,s) for q in range(1,m) if E[a[pw(y,q)]]==M[E[y]] for s in good if k*q%m<s<q]
        if not Q: continue
        q,s=random.choice(Q);u=E[y]
        uf=nx.utils.UnionFind(S.nodes);uf.union(r,u,M[u]);T=[];ed=list(S.edges);random.shuffle(ed)
        for v,w in list(M.items())+ed:
            if uf[v]!=uf[w]: uf.union(v,w);T.append((v,w))
        sw=set(random.choice([O[x] for x in range(N) if (E[x],E[a[x]])==(v,w)]) for v,w in T)
        sw|={O[y],O[pw(y,s)],O[pw(y,q)]}
        res.append(walk(N,[(c[v],a[v] if O[v] in sw else b[v]) for v in range(N)]))
        if len(res)==5: break
    return res
def sign(N,g):   # is there a homomorphism to 1, -1 with the values g = [(generator, value)]?
    col=[0]*N;col[0]=1;st=[0]
    while st:
        x=st.pop()
        for s,e in g:
            if not col[s[x]]: col[s[x]]=e*col[x];st.append(s[x])
            elif col[s[x]]!=e*col[x]: return False
    return True
for fn in sys.argv[1:]:
  dn=set()
  for line in open(fn):
    M,K,rest=line[1:].split(' ',2);M=int(M);K=int(K)
    A=ast.literal_eval(rest);k=len(A[0]);a,b,c=group(A);N=len(a)
    z=[b[a[b[a[x]]]] for x in range(N)]
    E,n=comp(None,[b,c,z],N);O,_=comp(None,[a,b],N);D,_=comp(None,[b,c],N)
    if N!=4*M*n: print('?',N,M,n);continue
    G=nx.MultiGraph();rep={}
    for x in range(N):
        if O[x] not in rep: rep[O[x]]=x;G.add_edge(E[x],E[a[x]],o=O[x])
    S=nx.Graph(G);d=S.degree(0);mu=M//d
    ac,_=comp(None,[a,c],N);aco=2*N//(2*(max(ac)+1))//2
    key=(N,n,d,mu,aco,G.has_edge(0,0))
    if key in dn: continue
    dn.add(key)
    res=[]
    for t in range(3):
        if n%2==0:
            P=None;H=S;marked=set()
        else:
            P=random.randrange(n);marked=set(S[P]);H=S.subgraph(set(S)-{P}-marked)
        mm=nx.max_weight_matching(H,maxcardinality=True)
        if 2*len(mm)!=len(H): res.append('nopm');continue
        T=nx.Graph();T.add_nodes_from(set(S)-{P});T.add_edges_from(mm)
        ed=[e for e in S.edges if P not in e];random.shuffle(ed)
        uf=nx.utils.UnionFind(T.nodes)
        for u,v in mm:uf.union(u,v)
        for u,v in ed:
            if uf[u]!=uf[v]:uf.union(u,v);T.add_edge(u,v)
        sw=set()
        for u,v in T.edges: sw.add(random.choice(list(G[u][v].values()))['o'])
        nb=[]
        Pn=set(o for o in range(len(rep)) if P is not None and (E[rep[o]]==P or E[a[rep[o]]]==P))
        for x in range(N):
            if P is not None and E[x]==P: nb.append((a[x],b[x]))
            elif O[x] in sw or O[x] in Pn: nb.append((c[x],a[x]))
            else: nb.append((c[x],b[x]))
        res.append(walk(N,nb))
    more=[]
    if n%2 and 2*(K+1)%M==0: more+=['%d-cycle'%(16 if (K+1)%M else 8),[cell(N,n,a,b,c,E,O,S) for _ in range(3)]]
    if n%2: more+=['ring',[ring(N,a,b,c,E,O,S) for _ in range(5)],
        'even bc' if sign(N,[(a,1),(b,-1),(c,-1)]) else '','bipartite' if sign(N,[(a,-1),(b,-1),(c,-1)]) else '']
    if n%2:
        r=double(N,M,a,b,c,z,E,O,S)
        if r: more+=['two parallel octagons',r]
    print(M,K,key,res,*more,flush=True)
