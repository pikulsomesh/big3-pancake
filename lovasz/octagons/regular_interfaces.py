# homogeneous families of mixed octagons between two circles X, Y: which never give one boundary circle?
import itertools
def orders(st,k):
    """orders of strands (i,s), i<k, s in st, homogeneous: comparisons depend only on i<,=,> and s"""
    out=set()
    for own in itertools.permutations(st):
        rk={s:own.index(s) for s in st}
        for eps in itertools.product([0,1],repeat=len(st)**2):
            e={(s,t):eps[a*len(st)+b] for a,s in enumerate(st) for b,t in enumerate(st)} # i<j: x_s^i < x_t^j ?
            def less(p,q):
                if p[0]==q[0]: return rk[p[1]]<rk[q[1]]
                if p[0]<q[0]: return bool(e[p[1],q[1]])
                return not e[q[1],p[1]]
            pts=[(i,s) for i in range(k) for s in st]
            r={p:sum(less(q,p) for q in pts if q!=p) for p in pts}
            if sorted(r.values())==list(range(len(pts))): out.add(tuple(sorted(pts,key=r.get)))
    return out
def count(A,X,Y):
    A=set(A);nx={};c=0
    for C in (X,Y):
        D=[p for p in C if p[0] in A]
        for a,p in enumerate(D): nx[p]=D[(a+1)%len(D)]
    seen=set()
    for p in nx:
        if p not in seen:
            c+=1
            while p not in seen: seen.add(p);i,s=nx[p];p=(i,(s-1)%4)
    return c
k=9
for name,sx,sy in (("XXYY",(0,1),(2,3)),("XXXY",(0,1,2),(3,))):
    OX,OY=orders(sx,k),orders(sy,k);tot=bad=0;prof={}
    for X in OX:
        for Y in OY:
            if count([0],X,Y)!=3: continue
            tot+=1;c=[count(range(j),X,Y) for j in range(1,k+1)]
            if 1 not in c: bad+=1;prof[tuple(c)]=prof.get(tuple(c),0)+1
    print(name,"orders",len(OX),len(OY),"families",tot,"never one circle",bad)
    for p,q in sorted(prof.items()): print("   counts for 1..%d members"%k,p,"x",q)
