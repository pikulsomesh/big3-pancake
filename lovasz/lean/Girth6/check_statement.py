"""Test of the statement `PotocnikVidali` in Main.lean on random small Cayley graphs.

Every cubic Cayley graph of girth 6 that is found must have signature (0,1,1) or (1,1,2), or be a
hexagonal grid on a torus, or be the Desargues graph. The definitions are the ones in the Lean files.
This checks that the statement was copied correctly. It does not prove the classification.

    python3 check_statement.py     # 45 seconds
"""
import random,time,collections
random.seed(5)
def mul(p,q): return tuple(q[i] for i in p)
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def cay(gens,cap):
    e=tuple(range(len(gens[0]))); idx={e:0}; L=[e]; adj=[]
    i=0
    while i<len(L):
        row=[]
        for g in gens:
            y=mul(L[i],g)
            if y not in idx:
                if len(L)>=cap: return None
                idx[y]=len(L);L.append(y)
            row.append(idx[y])
        adj.append(row);i+=1
    return adj
def cyc(adj,v,k):
    out=set()
    def go(p):
        if len(p)==k:
            if v in adj[p[-1]]: out.add(frozenset(frozenset((p[i],p[(i+1)%k])) for i in range(k)))
            return
        for w in adj[p[-1]]:
            if w not in p: go(p+[w])
    go([v]); return out
def iso(A,B):
    if len(A)!=len(B): return False
    n=len(A); order=[];par={0:None};q=[0]
    for u in q:
        for w in A[u]:
            if w not in par: par[w]=u;q.append(w)
    pos={u:i for i,u in enumerate(q)}
    back=[[w for w in A[u] if pos[w]<pos[u]] for u in q]
    m={0:0};used={0}
    def go(i):
        if i==n: return True
        u=q[i]
        for c in B[m[par[u]]]:
            if c not in used and all(m[w] in B[c] for w in back[i]):
                m[u]=c;used.add(c)
                if go(i+1): return True
                del m[u];used.discard(c)
        return False
    return go(1)
def honey(n):
    for a in range(1,n+1):
        if n%a: continue
        d=n//a
        for s in range(a):
            red=lambda x,y:((x-s*(y//d))%a)+a*(y%d)
            adj=[None]*(2*n)
            for x in range(a):
                for y in range(d):
                    z=red(x,y)
                    adj[z]=[n+red(x,y),n+red(x+1,y),n+red(x,y+1)]
                    adj[n+z]=[red(x,y),red(x-1,y),red(x,y-1)]
            if all(len(set(r))==3 for r in adj): yield (a,d,s),adj
des=[[(i+1)%10,(i-1)%10,i+10] for i in range(10)]+[[10+(i+3)%10,10+(i-3)%10,i] for i in range(10)]
cnt=collections.Counter();bad=[];seen=collections.Counter();t=time.time()
while time.time()-t<45:
    d=random.randint(5,12)
    def rp(): x=list(range(d));random.shuffle(x);return tuple(x)
    def ri():
        x=list(range(d));y=list(range(d));random.shuffle(y)
        for i in range(0,2*random.randint(1,d//2),2): x[y[i]],x[y[i+1]]=y[i+1],y[i]
        return tuple(x)
    if random.random()<.5: g=[ri(),ri(),ri()]
    else: s=rp(); g=[ri(),s,inv(s)]
    if len(set(g))<3: continue
    A=cay(g,400)
    if not A or any(len(set(r)-{i})<3 for i,r in enumerate(A)): continue
    if any(cyc(A,0,k) for k in(3,4,5)): continue
    C=cyc(A,0,6)
    if not C: continue
    sig=tuple(sorted(sum(frozenset((0,w)) in c for c in C) for w in A[0]))
    if sig in((0,1,1),(1,1,2)): cnt[sig]+=1;continue
    key=(len(A),sig)
    if seen[key]>4: continue
    seen[key]+=1
    if iso(A,des): cnt['des']+=1
    elif any(iso(A,B) for _,B in honey(len(A)//2)): cnt['honey',sig]+=1
    else: bad.append(key)
print(cnt,'bad',bad, len(seen))
print('desargues sig',[sum(frozenset((v,w)) in c for c in cyc(des,v,6)) for v in(0,10) for w in des[v]])
