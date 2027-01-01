# nodes with case splits: ('excl',S,V) | ('conn',S,V,N,H,links,[(j,node)]) | ('case',v,node with v in <t>,node with v not in <t>) | None
from td import *
from plan5 import openE
ED_={}
def edg(Q,r,lev):
    k=(tuple(Q),r,lev)
    if k not in ED_:
        L,d=((100000,2),(300000,3),(1000000,4),(3000000,5))[lev]
        ED_[k]=sorted(edges([('k',rels(Q)+[r],';'.join(Q))],L,d)['k'],key=lambda e:len(mids(e)))
    return ED_[k]
def jo(G,e):
    a,ds,b,z=e; return G.add(a,b,z[0]) if z[1]==0 else G.join(a,b)
def nodeV(S,V,N,i,depth,T,lv=3):
    r=RL[i]; Q=[WD[j] for j in S]+V; K=rels(Q)+[r]
    if exc(K): return ('excl',S,V)
    if depth>5 or time.time()>T: return None
    op_=lambda e:[v for w in mids(e) for v in openE(w,K,N)]
    best=None; N=list(N); wrap=[]; O=ONE([(str(j),rels(Q+[WD[j]])+[r]) for j in Hall if j not in S],300000)
    JX=[j for j in Hall if j not in S and not O[str(j)].startswith('excl')]
    def finish(E):
        def fl(H):
            G=base(set(H)); [jo(G,e) for e in E]; return G.done()
        if not fl(S): return None
        H=list(S)
        for j in JX+[j for j in Hall if j not in JX]:
            if j not in H and fl(H+[j]): H.append(j)
        J=[]
        for j in Hall:
            if j in H: continue
            n=('excl',S+[j],V) if j not in JX else nodeV(S+[j],V,N,i,depth+1,T,lv)
            if n is None: return None
            J.append((j,n))
        return ('conn',S,V,list(N),H,E,J)
    def wr(n):
        for v,s in reversed(wrap): n=('case',v,s,n)
        return n
    for lev in range(lv):
        C=edg(Q,r,lev); E=[e for e in C if not op_(e)]; n=finish(E)
        if n: return n
    if depth>=3 and V: return None
    tried=set()
    for rnd in range(6):
        for lev in range(lv):
            C=edg(Q,r,lev); E=[e for e in C if not op_(e)]; G=base(set(S)); [jo(G,e) for e in E]
            c=[]
            for e in C:
                G2=copy.deepcopy(G)
                if jo(G2,e):
                    vs=op_(e)
                    if 0<len(vs)<=2: c.append((len(vs),vs))
            c.sort(key=lambda x:x[0]); hit=False
            for _,vs in c[:12]:
                if tuple(vs) in tried or time.time()>T: continue
                tried.add(tuple(vs)); sub=[]; N0=list(N)
                for v in vs:
                    n=nodeV(S,V+[v],N0,i,depth+1,T,min(lv,2))
                    if n is None: break
                    sub.append((v,n)); N0=N0+[v]
                else:
                    wrap+=sub; N[:]=N0; hit=True; break
            if hit: break
        else: return None
        for lev in range(lv):
            C=edg(Q,r,lev); E=[e for e in C if not op_(e)]; n=finish(E)
            if n: return wr(n)
    return None
def cv(n): 
    if n is None: return Counter(['NONE'])
    if n[0]=='case': return Counter(['case'])+cv(n[2])+cv(n[3])
    return Counter([n[0]])+(sum((cv(m) for j,m in n[6]),Counter()) if n[0]=='conn' else Counter())
if __name__=='__main__':
    t=time.time(); FL=sorted({(i,tuple(f)) for k in(0,1) for i,n,q in pickle.load(open(f'td{k}.pkl','rb')) for f in fails(n)})
    def f(x):
        t=time.time(); n=nodeV(list(x[1]),[],[],x[0],1,t+float(sys.argv[1])); return x,n,round(time.time()-t)
    FL=FL[int(sys.argv[2])::int(sys.argv[3])]
    with ThreadPoolExecutor(5) as ex_: O=list(ex_.map(f,FL))
    for x,n,q in O: print(x,dict(cv(n)),q)
    print(time.time()-t); pickle.dump(O,open(f'tf{sys.argv[2]}.pkl','wb'))
