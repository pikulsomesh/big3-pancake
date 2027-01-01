"""Even rings of blocks with one more block, section 9.4 of PAIR_LINES.md, in the groups that pair_lines.g writes.
Needs networkx. Usage: python3 pair_rings.py groups.txt
Takes bipartite groups of order up to 4000 with an odd number of blocks, 3 seconds each.
Output: (N/2 mod 2, 'z' if the sum of theta along the ring is 1 and '1' if it is 0, order of the three octagons
on the two lines: 'tw' opposite, 'un' equal, number of cycles) and how often it was seen."""
import ast,time,sys,os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','check_pair_lines.py')).read()
exec(src.split("for fn in sys.argv")[0])
seen=set();tot=Counter()
for line in open(sys.argv[1]):
    m,K,rest=line[1:].split(' ',2);m=int(m);K=int(K);A=ast.literal_eval(rest)
    a,b,c=group(A);N=len(a)
    if N>4000: continue
    z=[b[a[b[a[x]]]] for x in range(N)];E,n=comp(None,[b,c,z],N);O,_=comp(None,[a,b],N);D,_=comp(None,[b,c],N)
    if N!=4*m*n or n%2==0 or not sign(N,[(a,-1),(b,-1),(c,-1)]): continue
    key=(m,K,N,max(comp(None,[a,c],N)[0])+1)
    if key in seen: continue
    seen.add(key)
    # parity
    par=[0]*N;done=[0]*N;done[0]=1;st=[0]
    while st:
        x=st.pop()
        for s in(a,b,c):
            if not done[s[x]]: done[s[x]]=1;par[s[x]]=1-par[x];st.append(s[x])
    S=nx.Graph();el=[[] for _ in range(n)]
    for x in range(N): S.add_edge(E[x],E[a[x]]);el[E[x]].append(x)
    rho=[c[b[x]] for x in range(N)]
    # positions on the two lines of a block: line index and octagon -> cyclic position
    pos=[]
    for w in range(n):
        P=[]
        x0=el[w][0]
        for s in (x0,z[x0]):
            d={};y=s;i=0
            while 1:
                d.setdefault(O[y],i);y=rho[y];i+=1
                if y==s: break
            P.append(d)
        pos.append(P)
    # note: both read in direction of rho from x0 and z x0; line directions: use even->: x0 and z x0 have the same parity
    def orient(w,l,p,i,j):
        d=pos[w][l];return ((d[i]-d[p])%m)<((d[j]-d[p])%m)
    nb=[{} for _ in range(n)]
    for x in range(N): nb[E[x]].setdefault(E[a[x]],[]).append(O[x])
    ev={}  # (block,octagon)-> even strand end
    for x in range(N):
        if par[x]==0: ev.setdefault((E[x],O[x]),x)
    res=Counter();t0=time.time();no=Counter()
    while time.time()-t0<3:
        r=random.randrange(n)
        def oct(M): return {(x,y):None for x,y in M.items()}
        M1=near(S,r);M2=near(S,r);del M1[r];del M2[r]
        o1={};o2={}
        for M,o in((M1,o1),(M2,o2)):
            for x in M:
                if x not in o: o[x]=o[M[x]]=random.choice(nb[x][M[x]])
        vis=set()
        for s in M1:
            if s in vis: continue
            if o1[s]==o2[s]: vis.add(s);continue
            C=[s];oc=[o1[s]];w=M1[s];use=2
            while w!=s:
                C.append(w);oc.append(o1[w] if use==1 else o2[w]);w=(M1 if use==1 else M2)[w];use=3-use
            vis|=set(C)
            if len(C)==2: oc=[o1[s],o2[s]]
            # holonomy: go along even transport: from line of block with even element on that line at octagon
            line=D[el[s][0]]
            for idx,w in enumerate(C):
                o=oc[idx]
                y=[x for x in el[w] if O[x]==o and par[x]==0 and D[x]==line]
                assert len(y)==1
                line=D[a[y[0]]]
            h=line==D[el[s][0]]
            Cs=set(C);R=S.subgraph([w for w in S if w not in Cs]);Dset={}
            tw=un=0
            for idx,w in enumerate(C):
                i,j=oc[idx-1],oc[idx]
                for t,os in nb[w].items():
                    if t in Cs: continue
                    good=[p for p in os if orient(w,0,p,i,j)!=orient(w,1,p,i,j)]
                    if not good: continue
                    if t not in Dset:
                        Dset[t]=len(nx.max_weight_matching(R.subgraph([y for y in R if y!=t]),True))*2==len(R)-1
                    if Dset[t]: tw=1;gg=(w,t,good[0]);break
                if tw: break
            # real count for some (w,t,p) into Dset, twisted or not
            L=[]
            for idx,w in enumerate(C):
                for t,os in nb[w].items():
                    if t in Cs: continue
                    for p in os: L.append((idx,w,t,p))
            random.shuffle(L)
            for idx,w,t,p in L[:3]:
                if len(R)>1:
                    MM=nx.max_weight_matching(R.subgraph([y for y in R if y!=t]),True)
                    if len(MM)*2!=len(R)-1: continue
                else: MM=[]
                t2=orient(w,0,p,oc[idx-1],oc[idx])!=orient(w,1,p,oc[idx-1],oc[idx])
                uf=nx.utils.UnionFind(S.nodes);uf.union(t,*C);sw=set(oc)|{p}
                ed=[(E[x],E[a[x]],O[x]) for x in range(N)];random.shuffle(ed)
                for u,v in MM: uf.union(u,v);sw.add(random.choice(nb[u][v]))
                for u,v,o in ed:
                    if uf[u]!=uf[v]: uf.union(u,v);sw.add(o)
                kk=walk(N,[(c[y],a[y] if O[y] in sw else b[y]) for y in range(N)])
                tot[(len(C)//2%2,'1' if h else 'z','tw' if t2 else 'un',kk)]+=1
    print(key,'n',n,flush=True)

for q in sorted(tot): print(q,tot[q])
