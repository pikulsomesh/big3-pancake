from rule import canon_br, count_cycles, bracelets
import itertools
def allG(n): return [(x,C) for x in range(1,n+1) for C in bracelets([e for e in range(1,n+1) if e!=x])]
G={n:allG(n) for n in range(5,9)}
def cyc(v,n): return (v-1)%n+1
def adj(C,u,v):
    L=len(C); i=C.index(u); return C[(i+1)%L]==v or C[(i-1)%L]==v
offs=[-2,-1,1,2]
absv=['1','2','n','n-1']
def val(spec,x,n):
    if isinstance(spec,int): return cyc(x+spec,n)
    return {'1':1,'2':2,'n':n,'n-1':n-1}[spec]
specs=offs+absv
xconds={'all':lambda x,n:True,'x<n':lambda x,n:x<n,'x>1':lambda x,n:x>1,'1<x<n':lambda x,n:1<x<n,'x even':lambda x,n:x%2==0,'x odd':lambda x,n:x%2==1}
results=[]
for f,g in itertools.combinations(specs,2):
    for neg in (False,True):
        for xc,xf in xconds.items():
            ok=True; res=[]
            for n in range(5,9):
                S=set()
                for x,C in G[n]:
                    if not xf(x,n): continue
                    u,v=val(f,x,n),val(g,x,n)
                    if u==x or v==x or u==v: continue
                    a=adj(C,u,v)
                    if a!=neg: S.add((x,C))
                c=count_cycles(n,S); res.append(c)
                if c!=1: ok=False; break
            if ok: print('WORKS',f,g,'neg' if neg else '', xc, res)
            results.append((res,f,g,neg,xc))
results.sort(key=lambda r:(-len(r[0]),r[0][-1]))
print('best partial:',results[:8])
