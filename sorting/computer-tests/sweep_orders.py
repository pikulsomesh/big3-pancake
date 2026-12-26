import sys, itertools
from collections import defaultdict
n=int(sys.argv[1])
idt=tuple(range(n))
def ln(p): return sum(p[j]>p[i] for i in range(n) for j in range(i))
def subs(dirn):
    out=[]
    for m in range(1<<(n-1)):
        I=[i for i in range(n-1) if m>>i&1]
        if dirn=='D': I=I[::-1]
        p=list(idt)
        for i in I: p[i],p[i+1]=p[i+1],p[i]
        out.append((tuple(p),len(I)))
    return out
G={'D':subs('D'),'U':subs('U')}
mul=lambda p,g: tuple(p[i] for i in g)
LN={p:ln(p) for p in itertools.permutations(range(n))}
def reach(pat,red):
    S={idt}
    for ch in pat:
        T=set()
        for p in S:
            for g,l in G[ch]:
                q=mul(p,g)
                if not red or LN[q]==LN[p]+l: T.add(q)
        S=T
    return S
for a in range(0,4):
  for b in range(0,4):
    if not 1<=a+b<=(5 if n<=5 else 4 if n==6 else 3): continue
    pats=sorted(set(itertools.permutations('D'*a+'U'*b)))
    R=[reach(p,True) for p in pats]; 
    full=[reach(p,False) for p in pats] if n<=5 else None
    print(n,(a,b),"patterns",len(pats),"reduced: all orders same:",all(r==R[0] for r in R),len(R[0]),
      ("| allowing wasted swaps: %s"%sorted({len(f) for f in full})) if full else "",flush=True)
# exchange property of the support (degrees per sweep) for pattern D^2U^2
if n<=5:
    sup=defaultdict(set); sup[idt]={()}
    for ch in 'DDUU':
        N=defaultdict(set)
        for p,S in sup.items():
            for g,l in G[ch]:
                q=mul(p,g)
                if LN[q]==LN[p]+l: N[q]|={s+(l,) for s in S}
        sup=N
    bad=0
    for p,S in sup.items():
        for x in S:
            for y in S:
                for i in range(4):
                    if x[i]>y[i] and not any(x[j]<y[j] and tuple(x[k]-(k==i)+(k==j) for k in range(4)) in S for j in range(4)): bad+=1
    print("exchange property violations",bad,"over",len(sup),"permutations")
