# the whole tree for each relation: node = ('excl',S,V) | ('conn',S,V,N,Hs,links,J) with children nodes
from tb import *
import threading
R=pickle.load(open('tb.pkl','rb')); Q3={x[0]:x for x in pickle.load(open('tc.pkl','rb'))}
LEV=((100000,2,1),(300000,3,2),(1000000,4,3))
def exc(K,lim=1000000): return ONE([('x',K)],lim)['x'].startswith('excl')
def node(S,i,depth=0):
    r=RL[i]; Q=[WD[j] for j in S]; K=rels(Q)+[r]
    if exc(K): return ('excl',S)
    best=None
    for L,d,cap in LEV[:2 if depth<9 else 3]:
        E=free(edges([('k',K,';'.join(Q))],L,d)['k'],K,cap)
        E=[e for e in E]
        def fl(H):
            G=base(set(H))
            for a,ds,b,z in E: G.add(a,b,z[0]) if z[1]==0 else G.join(a,b)
            return G.done()
        if not fl(S): continue
        H=list(S)
        for j in Hall:
            if j not in H and fl(H+[j]): H.append(j)
        J=[j for j in Hall if j not in H]
        o=ONE([(str(j),rels(Q+[WD[j]])+[r]) for j in J],300000)
        J2=[j for j in J if not o[str(j)].startswith('excl')]
        if best is None or len(J2)<best[0]: best=(len(J2),H,J,E,J2)
        if not J2: break
    if best is None: return ('FAIL',S)
    n,H,J,E,J2=best
    return ('conn',S,H,E,[(j,('excl',S+[j]) if j not in J2 else node(S+[j],i,depth+1)) for j in J])
def fails(n):
    if n[0]=='FAIL': return [n[1]]
    return [] if n[0]=='excl' else [f for j,m in n[4] for f in fails(m)]
def cnt(n): return Counter([n[0]+str(len(n[1]))])+(sum((cnt(m) for j,m in n[4]),Counter()) if n[0]=='conn' else Counter())
if __name__=='__main__':
    t=time.time(); bad=[x[0] for x in R if x[5]]
    a,b=int(sys.argv[1]),int(sys.argv[2])
    with ThreadPoolExecutor(6) as ex_: O=list(ex_.map(lambda i:(i,node([],i),round(time.time()-t)),bad[a::b]))
    for i,n,q in O: print(i,RL[i],dict(cnt(n)),'FAILS',fails(n),q)
    pickle.dump(O,open(f'td{a}.pkl','wb'))
