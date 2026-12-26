"""Is the fewest-flips cost convex in the choice of lift? (No.) Usage: convexity_test.py N DEPTH
For each arrangement and parity, treats the cost as a function of the vector of net
crossings (one integer per pancake) and looks for violations of the discrete midpoint
inequality and for local minima that are not global."""
import sys,itertools
from collections import defaultdict
n,D=int(sys.argv[1]),int(sys.argv[2])
# state: (list p, m vector). odd-numbered flips = left steps.
st=(tuple(range(n)),(0,)*n); f=[{st:0},{}]; layer=[st]
for T in range(1,D+1):
    left=T%2==1; new=[]
    for p,m in layer:
        for c in (0,1,2):
            m2=list(m)
            if left:
                q=p if c==0 else (p[-1:]+p[:-1] if c==1 else (p[-1],p[-2])+p[:-2])
                for x in p[n-c:]: m2[x]+=1
            else:
                q=p if c==0 else (p[1:]+p[:1] if c==1 else p[2:]+(p[1],p[0]))
                for x in p[:c]: m2[x]-=1
            s=(q,tuple(m2))
            if s not in f[T%2]: f[T%2][s]=T; new.append(s)
    layer=new
print("states",len(f[0]),len(f[1]))
for par in (0,1):
    by=defaultdict(dict)
    for (p,m),v in f[par].items(): by[p][m]=v
    bad=tot=0;ex=None;localbad=0
    for p,F in by.items():
        items=[(m,v) for m,v in F.items() if v<=D//2+2]
        for (a,u),(b,v) in itertools.combinations(items[:400],2):
            hi=tuple(-((-x-y)//2) for x,y in zip(a,b)); lo=tuple((x+y)//2 for x,y in zip(a,b))
            tot+=1
            if F.get(hi,D+1)+F.get(lo,D+1)>u+v:
                bad+=1; ex=ex or (p,a,u,b,v,hi,F.get(hi),lo,F.get(lo))
        # local minima under single/set moves +-1_S vs global min
        g=min(F.values())
        for m,v in F.items():
            if v>g and v<=D-4:
                if all(F.get(tuple(x+s*((S>>i)&1) for i,x in enumerate(m)),99)>=v for S in range(1,1<<n) for s in (1,-1)): localbad+=1
    print("parity",par,"midpoint violations",bad,"of",tot,"nonglobal local minima",localbad,ex)
