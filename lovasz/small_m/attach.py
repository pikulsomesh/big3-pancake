# Largest sets of neighbours in C and near C, for a point z off C, from the rules (R1),(R2) of SMALL_M.md section 3.
# A "path" from z to C is written as (kind, i): P: z k P_i ; U: z k U_i h_i ; M: z k y k' P_i (y in a possible pair at P_i).
# A path ends on C at node 2i (P_i) or 2i+1 (h_i) and uses w hexagons off C (1, 1, 2).
import sys
from itertools import combinations
def run(L):
    n=2*L
    paths=[('P',i) for i in range(L)]+[('U',i) for i in range(L)]+[('M',i) for i in range(L)]
    end={p:(2*p[1] if p[0]!='U' else 2*p[1]+1) for p in paths}; ln={'P':2,'U':3,'M':4}
    def cyc(p,q):  # number of hexagons of the shorter cycle p+arc+q (edges/2); None if the ends agree
        d=abs(end[p]-end[q]); d=min(d,n-d); return (ln[p[0]]+ln[q[0]]+d)/2, d
    def ok(p,q):
        c,d=cyc(p,q)
        if ln[p[0]]+ln[q[0]]<d: return False           # C is isometric
        return c>=5                                    # (1): no cycle with <=4 hexagons
    def theta(p,q,r):                                  # two short cycles with a common path of >= 2 edges: impossible
        sh=lambda x,y: cyc(x,y)[0]<=min(L-1,8)
        return any(ln[y[0]]>1 and sh(x,y) and sh(y,z) for x,y,z in ((p,q,r),(q,p,r),(p,r,q)))
    best={}
    def rec(S,cand,wt,name,lim=None):
        w=sum(wt(x) for x in S); best[name]=max(best.get(name,0),w)
        for j,x in enumerate(cand):
            if all(not theta(x,y,z) for y,z in combinations(S,2)): rec(S+[x],[y for y in cand[j+1:] if ok(x,y)],wt,name)
    C0=[p for p in paths if p[0]!='M']; M=[p for p in paths if p[0]=='M']
    rec([],C0,lambda x:1,'kC'); rec([],M,lambda x:1,'kM'); rec([],C0+M,lambda x:1,'kT')
    own=('P',0); w0=lambda x:0 if x is own else 1        # a point R of a pair at P_0: own path like P
    good=lambda c:[x for x in c if x!=own and ok(own,x)]
    rec([own],good(C0),w0,'rC'); rec([own],good(M),w0,'rM'); rec([own],good(C0+M),w0,'rT')
    # z = U_0 itself: own path U_0 h_0 of one edge, only M-neighbours
    ln['U0']=1; ou=('U0',0); end[ou]=1; rec([ou],[x for x in M if ok(ou,x)],lambda x:0 if x is ou else 1,'uM')
    return best
if __name__=='__main__':
    for L in range(5,15): print(L,run(L))
