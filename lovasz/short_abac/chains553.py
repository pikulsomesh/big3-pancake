from tc import *
import itertools,collections
d='aba'
X={'c':'c','cd':'c'+d,'dc':d+'c','dcd':d+'c'+d}
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==x: o.pop()
        else: o.append(x)
    while len(o)>1 and o[0]==o[-1]: o=o[1:-1]
    return ''.join(o)
seen={};res=collections.Counter();det={}
for r in (3,4):
    for xs in itertools.product(X,repeat=r):
        w=red(''.join('a'+X[x] for x in xs))
        if not w: print('trivial',xs); continue
        cyc=min([w[i:]+w[:i] for i in range(len(w))]+[w[::-1][i:]+w[::-1][:i] for i in range(len(w))])
        if cyc in seen: continue
        seen[cyc]=xs
        t=tc(grp(5,5,3,[cyc]),['b','c'],200000)
        o=None if t[0] is None else t[0]*10
        res[(r,o)]+=1; det.setdefault((r,o),[]).append((xs,cyc))
for k in sorted(res,key=str): print(k,res[k],det[k][:3])
