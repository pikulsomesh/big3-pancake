import itertools, numpy as np
from scipy.optimize import linprog
from functools import lru_cache
def cfun(n):
    V=10**6
    def s(i): return i*(2*n+1-i)/2
    def C(k): return min([s(i) for i in range(k,2*k-1)]+[n*(2*k-1)])
    best=[0]*(4*n+50)
    for i in range(1,len(best)):
        best[i]=max([s(i) if i<=2*n else 0]+[best[i-1]]*0+[C(k) for k in range(1,min(i,2*n)+1)])
    def c(i,v=V):
        j=min(i,v-i)
        if j<=0: return 0
        return best[min(j,len(best)-1)]   # valid: C(k) for k<=j ; s(j) for both sides
    return c
@lru_cache(None)
def G(n,s,p,t):
    """least g for a part type with t block triples (real q,e)"""
    k=s+2*p; z=s+p; deg=n*k-2*p-t; Q=(k*k-z-3*p)/2
    # max q+e, q+3e<=Q, 2q+3e<=deg
    if 2*Q<=deg: m=Q
    else:
        # vertices: (q=deg/2,e=0), intersection q=deg-Q, e=(2Q-deg)/3 if deg>=Q
        m=max(deg/2, (deg-Q)+(2*Q-deg)/3 if deg>=Q else 0)
    return n*(z-2)+deg-3*m if True else 0
