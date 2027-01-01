# chains of derived relations that make a finite group easy; result m/chd{k}.json: list of levels [(w, cert)], facts
from hxd import *
import itertools
import numpy as np
T0=time.time(); BIN='/tmp/bin77'
def tab(R,to=3):
    try: return subprocess.run([BIN+'/table','7','7','b,c']+R,capture_output=True,text=True,timeout=to).stdout.split('\n')
    except subprocess.TimeoutExpired: return None
k=sys.argv[1]; sys.path.insert(0,'/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/certificates'); sys.argv=['x']
import fin as FM
R=FM.MORE[k] if k in FM.MORE else [ct.cyc(int(x)) for x in k.split('_')]; W={"819_1911":"bccbccccbcccbccbccccbcccbccbccccbcccbccbccccbccc","1365_1911":"bcbcbccccbcccbccbcbcbccccbcccbcc"}.get(k,""); R=R+["".join("a"+y for y in W)] if W else R; base=R
D=tab(base,300); N=int(D[0]); t=np.array(list(map(int,D[7].split())))
P=[t[i::3] for i in range(3)]; I=np.arange(N)
def perm(w):
    p=I
    for c in w: p=P['abc'.index(c)][p]
    return p
assert all((perm(w)==I).all() for w in R)
cand=set()
for n in range(4,14):
    for u in itertools.product('abc',repeat=n):
        u=''.join(u)
        if u[0]!='a' or any(x==y for x,y in zip(u,u[1:]+u[0])) or 'aba' in u+u or 'bab' in u+u or u in(u+u)[1:-1] or u!=min(u[i:]+u[:i] for i in range(n)): continue
        p=perm(u); q=p; o=1
        while not (q==I).all() and o*n<50: q=p[q]; o+=1
        if (q==I).all() and o*n<=48: cand.add(u*o)
for n in (2,3,4):
    for y in itertools.product(range(2,14),repeat=n):
        if sum(y)%2==n%2 and y==min(y[i:]+y[:i] for i in range(n)):
            w=''.join('a'+dw(z) for z in y)
            if (perm(w)==I).all(): cand.add(w)
            w=ct.sw(w)
            if (perm(w)==I).all(): cand.add(w)
C=sorted(cand-set(R),key=len)[:600]+[w for w in base if w not in R]; print(k,N,D[2],len(cand),round(time.time()-T0),flush=True)
lev=[]; cur=list(R); T0=time.time()
for L in (30000,100000,100000,100000,100000,100000,300000,300000,300000,300000,1000000,1000000,1000000,1000000,1000000):
    pool=[w for w in C if w not in cur]; pv=[]
    for a in range(0,len(pool),200): pv+=[w for w,y in zip(pool[a:a+200],prv(cur,pool[a:a+200],L)) if y]
    triv=set()
    with ThreadPoolExecutor(3) as e: g=[(w,x) for w,x in zip(pv[:60],e.map(lambda w:ct.wd(cur,w,(1000,10000,L)),pv[:60])) if x]
    g.sort(key=lambda z:len(z[1])); new=[z for z in g if len(z[1])<20000][:8] or g[:1]
    if new: lev.append(new); cur+=[w for w,_ in new]
    d=tab(cur,15); f=d[2] if d and d[0]==str(N) else None
    print(k,L,len(pv),[(len(x),len(w)) for w,x in new],f,round(time.time()-T0),flush=True)
    json.dump([lev,R,base,f],open(f'm/chd{k}.json','w'))
    if f and sum(map(int,f.split()[2:]))<20000: break
