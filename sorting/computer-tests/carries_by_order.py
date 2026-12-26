import sys, itertools
n=int(sys.argv[1]); A=int(sys.argv[2])
idt=tuple(range(n))
LN={p:sum(p[j]>p[i] for i in range(n) for j in range(i)) for p in itertools.permutations(range(n))}
def subs(d):
    out=[]
    for m in range(1<<(n-1)):
        I=[i for i in range(n-1) if m>>i&1]; r=sum(1 for i in I if i+1 not in I)
        if d=='D': I=I[::-1]
        p=list(idt)
        for i in I: p[i],p[i+1]=p[i+1],p[i]
        out.append((tuple(p),len(I),r))
    return out
G={'D':subs('D'),'U':subs('U')}
def best(pat,red):
    S={idt:0}
    for ch in pat:
        T={}
        for p,v in S.items():
            for g,l,r in G[ch]:
                q=tuple(p[i] for i in g)
                if red and LN[q]!=LN[p]+l: continue
                if T.get(q,-1)<v+r: T[q]=v+r
        S=T
    return S
for a in range(1,A+1):
  for b in range(0,A+1):
    if a+b>A+1: continue
    pats=sorted(set(itertools.permutations('D'*a+'U'*b)))
    for red in (True,False):
        R=[best(p,red) for p in pats]
        dif=[p for p in R[0] if len({r.get(p) for r in R})>1]
        sp=max([max(r[p] for r in R)-min(r[p] for r in R) for p in dif],default=0)
        print(f"n={n} sweeps {a} left {b} right, {'reduced' if red else 'any'}: orders {len(pats)}, targets {len(R[0])}, max carries depends on order for {len(dif)}, spread {sp}",dif[:2],flush=True)
