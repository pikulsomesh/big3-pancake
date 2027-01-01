import sys,re,json,time,subprocess,os
sys.path.insert(0,'/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/certificates')
from collections import Counter,defaultdict
from math import gcd
from concurrent.futures import ThreadPoolExecutor
import certs; from certs import gen,W as WW_,cd
from words import rels,rel,comm
certs.GEN[0]='/tmp/bin57/gen'
from quad import T1,WT,WW,op
from wl import WD,nohex,steps
S='/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/Checked/Short77.lean'
s=open(S).read(); ex=eval(re.search(r'def extra77 : List ℕ := (\[.*?\])',s).group(1)); exP=eval(re.search(r'def extraP77 [^=]*= (\[.*?\])\n\n',s,re.S).group(1))
def dig(n): x='%x'%n; x=x.zfill(3 if len(x)<4 else 4); return WW_([int(c,16) for c in x])
num={}
EX=[dig(n) for n in ex]; EXP=[(dig(a),dig(b)) for a,b in exP]
R1=[r for r in T1 if r not in EX]
dw=lambda i:'bc'*(i//2)+'b'*(i%2)
def tryg(R,lims=(1000,5000,30000),tgt=None,mode='d'):
    for L in lims:
        try: return gen(7,7,R,tgt,mode,L)
        except AssertionError: pass
    return None
def edges(X,L,dep):   # X: list (key, rels, word or '')
    f=lambda c: subprocess.run(['./arcw',str(L),str(dep),os.environ.get('MX','1')],input=''.join(f"{a}|{';'.join(b)}|{p}\n" for a,b,p in c),capture_output=True,text=True).stdout
    with ThreadPoolExecutor(4) as e: o=''.join(e.map(f,[X[i::16] for i in range(16)]))
    D={}
    for l in o.split('\n'):
        if not l: continue
        l=l.split(' '); E=[]
        for t in l[1:]:
            a,ds,b,z=t.split('|'); E.append((tuple(map(int,a.split(','))),tuple(map(int,ds.split(','))) if ds else (),tuple(map(int,b.split(','))),tuple(map(int,z.split(',')))[:2]))
        D[l[0]]=E
    return D
def mids(e):
    (s0,i0),ds,_,_=e; w='a'*s0+dw(i0)+'a'; o=[]
    for d in ds[:-1]: w+=dw(d)+'a'; o.append(w)
    return o
MC={}
def midok(w,key,R):       # certificates that w is not on the loop, under relations R
    k=(w,key)
    if k not in MC:
        out=[]
        for e in range(14):
            v=w+dw(e); c=tryg(R+rel(v+'a'*(len(v)%2)))
            if c is None: out=None; break
            out.append(c)
        MC[k]=out
    return MC[k]
class Graph:
    """components of the exits with exact powers of t; edges with a power of another word only join"""
    def __init__(s): s.p={(a,i):((a,i),0) for a in(0,1) for i in range(2,14 if a else 12)}; s.g={k:0 for k in s.p}; s.q={k:k for k in s.p}
    def f(s,x):
        o=0
        while s.p[x][0]!=x: x,o=s.p[x][0],o+s.p[x][1]
        return x,o
    def add(s,x,y,v):    # x ~ t^v y ; returns True if something new
        (a,i),(b,j)=s.f(x),s.f(y)      # x ~ t^i a, y ~ t^j b
        s.join(x,y)
        if a==b:
            g=gcd(s.g[a],i-v-j); n=g!=s.g[a]; s.g[a]=g; return n
        s.p[a]=(b,v+j-i); s.g[b]=gcd(s.g[a],s.g[b]); return True
    def fq(s,x):
        while s.q[x]!=x: x=s.q[x]
        return x
    def join(s,x,y):
        a,b=s.fq(x),s.fq(y)
        if a!=b: s.q[a]=b; return True
        return False
    def done(s): return len({s.fq(x) for x in s.p})==1 and any(s.g[s.f(x)[0]]==1 for x in s.p)
def base(H):
    E,f1,f2=steps(H); G=Graph()
    for x,y,_ in E: G.add(x,y,0)
    if f1: G.add((1,13),(1,2),-1)
    if f2: G.add((0,2),(0,11),1)
    return G
