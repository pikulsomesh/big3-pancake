# the groups of order 60 and 120 left by chains553.py: all quotients with the given orders, Hamilton cycle of each
import sys, random
sys.path.insert(0,'.')
import tc as M
def group(rels,maxc=20000):
    # regular representation: coset enumeration over the trivial group, returns the table
    import types
    G='abc'; src=open(M.__file__).read().split("def grp")[0].replace("return sum(1 for i in range(len(T)) if par[i]==i),None","return [ {g:find(T[i][g]) for g in G} if par[i]==i else None for i in range(len(T))],None")
    d={}; exec(src,d); t=d['tc'](rels,[],maxc)[0]; ix=[i for i,x in enumerate(t) if x]; no={i:j for j,i in enumerate(ix)}
    return [[no[t[i][g]] for g in G] for i in ix]
def run(t,w,x=0):
    for ch in w: x=t[x]['abc'.index(ch)]
    return x
def order(t,w):
    k=1
    while True:
        if run(t,w*k)==0: return k
        k+=1
def ham(t,seed=1,lim=2000000):
    n=len(t); random.seed(seed); adj=t
    while True:                                    # rotation-extension
        p=[0];pos={0:0}
        for _ in range(200*n):
            e=p[-1]; fr=[y for y in adj[e] if y not in pos]
            if fr: y=min(fr,key=lambda z:(sum(u not in pos for u in adj[z]),random.random())); pos[y]=len(p); p.append(y)
            else:
                if len(p)==n and p[0] in adj[e]: return p
                y=random.choice(adj[e]); i=pos[y]; p[i+1:]=p[i+1:][::-1]
                for j in range(i+1,len(p)): pos[p[j]]=j
def info(name,rels):
    t=group(rels); n=len(t)
    par=[None]*n; par[0]=0; q=[0]; bip=True
    for x in q:
        for y in t[x]:
            if par[y] is None: par[y]=1-par[x]; q.append(y)
            elif par[y]==par[x]: bip=False
    orders=[order(t,w) for w in ('ab','ac','bc','abac')]
    h=ham(t); assert len(set(h))==n and all(h[(i+1)%n] in t[h[i]] for i in range(n))
    print(name,'order',n,'bipartite',bip,'|ab|,|ac|,|bc|,|abac| =',orders,'Hamilton cycle walked:',len(h)); return t
W={'P':'abcabcabc','Q':'abcbacabcbac','R':'ababacacababacac'}
base=M.grp(5,5,3)
for k,w in W.items():
    t=info(k,base+[w]); n=len(t)
    # words for all elements, normal closures of single elements
    wd={0:''}; q=[0]
    for x in q:
        for g,y in zip('abc',t[x]):
            if y not in wd: wd[y]=wd[x]+g; q.append(y)
    # every nontrivial normal subgroup contains the normal closure of some element x != 1
    closures={}
    for x in range(1,n):
        t2=group(base+[w,wd[x]]); closures.setdefault(len(t2),[]).append(wd[x])
    for m,ws in sorted(closures.items()):
        print('   order of the quotient by the normal closure of one element:',m,' number of such elements:',len(ws))
        if m>10: info('     quotient of '+k,base+[w,ws[0]])
