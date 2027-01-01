# tree: Q words in <t>, N words not in <t>, S numbers of held words, H allowed superset
import sys,pickle,copy,itertools
from plan4 import *
UC={}
def openE(w,K,N):         # the even words v with v in <t> not excluded, or None if too many
    k=(w,tuple(K))
    if k not in UC:
        L=[(str(e),K+rel(w+dw(e)+'a'*(len(w+dw(e))%2))) for e in range(14)]
        for lim in(3000,300000):
            o=ONE(L,lim); L=[x for x in L if not o[x[0]].startswith('excl')]
            if not L: break
        UC[k]=[w+dw(int(x[0]))+'a'*(len(w+dw(int(x[0])))%2) for x in L]
    return [v for v in UC[k] if v not in N]
def oth(Q,S,r):
    c=[j for j in nh if j not in S and (j,r) in CPs and all(ok2(i,j) for i in S)]
    o=ONE([(str(j),rels(Q+[WD[j]])+[r]) for j in c],300000)
    return [j for j in c if not o[str(j)].startswith('excl')]
def cnd(Q,r,lev):
    k=(tuple(Q),r,'c',lev)
    if k not in EC:
        L,dep=((100000,2),(300000,3),(1000000,3))[lev]
        EC[k]=sorted(edges([('k',rels(Q)+[r],';'.join(Q))],L,dep)['k'],key=lambda e:len(mids(e)))
    return EC[k]
class Fail(Exception): pass
def tree(Q,N,S,H,r,depth):
    """returns (Q,N,S,H,links,[(v,subtree)...])"""
    K=rels(Q)+[r]; G=base(set(H)); u=[]; br=[]; N=list(N)
    def run(lev,allow):
        nonlocal G
        for e in cnd(Q,r,lev):
            if G.done(): return
            a,ds,b,z=e; z=(z[0],z[1]); G2=copy.deepcopy(G); new=G2.add(a,b,z[0]) if z[1]==0 else G2.join(a,b)
            if not new: continue
            vs=[v for w in mids(e) for v in openE(w,K,N)]
            if len(vs)>allow: continue
            try: sub=[(v,node(Q+[v],N+vs[:i],S,r,depth+1)) for i,v in enumerate(vs)]
            except Fail: continue
            br.extend(sub); N.extend(vs); G=G2; u.append(e)
    for allow in((0,) if depth>=3 else (0,1,2)):
        for lev in(0,1,2):
            run(lev,allow)
            if G.done(): return (Q,N,S,H,u,br)
    raise Fail
def node(Q,N,S,r,depth):
    o=oth(Q,S,r)
    if ONE([('x',rels(Q)+[r])],1000000)['x'].startswith('excl'): return ('excl',Q)
    try: return ('all',tree(Q,N,S,S+o,r,depth))
    except Fail: pass
    T=tree(Q,N,S,S,r,depth); H=list(S)
    for j in o:
        try: T=tree(Q,N,S,H+[j],r,depth); H.append(j)
        except Fail: pass
    return ('split',T,[(j,node(Q+[WD[j]],N,S+[j],r,depth+1)) for j in o if j not in H])
if __name__=='__main__':
    t=time.time(); Y=pickle.load(open('plan4.pkl','rb'))
    bad=sorted({(Z[0][0][0],Z[0][2]) for Z in Y if any(y[3] is None for y in Z)}); print(len(bad))
    def f(x):
        try: return x,node([WD[x[0]]],[],[x[0]],x[1],0),time.time()-t
        except Fail: return x,None,time.time()-t
    with ThreadPoolExecutor(6) as ex_: R=list(ex_.map(f,bad))
    pickle.dump(R,open('plan5.pkl','wb')); print(time.time()-t); print([(x,round(q)) for x,n,q in R if n is None])
