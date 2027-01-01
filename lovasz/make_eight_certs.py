"""Certificates for lean/EvenEight/CertData.lean, TurnData.lean and lean/ReflSmall/Data.lean (EVEN_OVERLAP_SMALL.md, sections 6, 7, 11).

Coset enumeration for <b, c> with a log of every deduction. Letters: 0 = a, 1 = b, 2 = c.
Run: python3 make_eight_certs.py   (writes the three Lean files; Lean checks the certificates itself)
"""
import itertools
import os

def rots(w):
    r=[tuple(w[i:]+w[:i]) for i in range(len(w))]
    return r+[tuple(reversed(x)) for x in r]
class TC:
    def __init__(s,rels,limit=3000):
        s.W=[()];s.F=[];s.t=[{}];s.par=[0];s.limit=limit
        s.R=sorted(set(x for w in rels for x in rots(list(w))),key=lambda x:(len(x),x))
        s.q=[]
        s.new(0,1,0,None);s.put(0,1,0,0);s.new(0,2,0,None);s.put(0,2,0,1)
    def new(s,i,g,j,path): s.F.append((i,g,j,path));return len(s.F)-1
    def find(s,x):
        while s.par[x]!=x:x=s.par[x]
        return x
    def put(s,i,g,j,f):
        s.t[i][g]=(j,f);s.t[j][g]=(i,f)
    def define(s,i,g):
        k=len(s.W)
        if k>s.limit: raise OverflowError
        s.W.append((g,)+s.W[i]);s.t.append({});s.par.append(k)
        s.put(i,g,k,s.new(i,g,k,None));return k
    def add(s,i,g,j,path):
        """path: fact ids from j to i, word g::u a relation"""
        for x,y in ((i,j),(j,i)):
            if g in s.t[x]:
                k,f=s.t[x][g]
                if k!=y:
                    n=s.new(i,g,j,path)
                    # x-g->k , x-g->y : y = k. path from k to y : f, n ; gives (y,e,k)
                    s.merge(y,k,s.new(y,3,k,[f,n])); 
                return
        s.put(i,g,j,s.new(i,g,j,path))
    def merge(s,x,y,f):
        todo=[(x,y,f)]
        while todo:
            x,y,f=todo.pop()
            if s.par[x]!=x or s.par[y]!=y:
                # lift to representatives
                px=[];a=x
                while s.par[a]!=a: px.append(s.ef[a]);a=s.par[a]
                py=[];b=y
                while s.par[b]!=b: py.append(s.ef[b]);b=s.par[b]
                if a==b: continue
                # path from b to a : reversed py, f, px
                f=s.new(a,3,b,py[::-1]+[f]+px);x,y=a,b
            if x==y: continue
            if x>y:x,y=y,x
            # y dies
            s.par[y]=x; s.ef=getattr(s,'ef',{}); s.ef[y]=f
            ent=s.t[y];s.t[y]={}
            for g,(m,h) in ent.items():
                if m!=y and g in s.t[m] and s.t[m][g][0]==y: del s.t[m][g]
                mm=x if m==y else m
                # new fact x -g-> mm ; path from mm to x
                p=([f] if m==y else [])+[h]+[f]
                if g in s.t[x]:
                    k,h2=s.t[x][g]
                    if k!=mm: todo.append((mm,k,s.new(mm,3,k,[h2]+[f]+[h]+([f] if m==y else []))))
                elif g in s.t[mm]:
                    k,h2=s.t[mm][g]
                    n=s.new(x,g,mm,p)
                    if k!=x: todo.append((x,k,s.new(x,3,k,[h2,n])))
                else: s.put(x,g,mm,s.new(x,g,mm,p))
    def scan(s,x,w,fill):
        # w = g1..gn acts: gn first. closed path from x
        seq=w[::-1]
        while True:
            x=s.find(x)
            f,i,pf=x,0,[]
            while i<len(seq) and seq[i] in s.t[f]: f,h=s.t[f][seq[i]];pf.append(h);i+=1
            if i==len(seq):
                if f!=x: s.merge(f,x,s.new(f,3,x,pf))
                return
            b,j,pb=x,len(seq)-1,[]
            while j>i and seq[j] in s.t[b]: b,h=s.t[b][seq[j]];pb.append(h);j-=1
            if j==i:
                # f -seq[i]-> b ; path from b to f : reversed(pb)... b->x , x->f
                s.add(f,seq[i],b,pb[::-1]+pf);return
            if not fill:return
            s.define(f,seq[i])
    def run(s,small=True):
        x=0
        while x<len(s.W):
            if s.par[x]==x:
                for w in s.R:
                    if s.par[x]!=x:break
                    s.scan(x,w,True)
                if s.par[x]==x:
                    for g in range(3):
                        if g not in s.t[x]: s.define(x,g)
            x+=1
        return [i for i in range(len(s.W)) if s.par[i]==i]
    def cert(s,live):
        need=set()
        st=[s.t[i][g][1] for i in live for g in range(3)]
        while st:
            f=st.pop()
            if f in need:continue
            need.add(f)
            if s.F[f][3]: st+=s.F[f][3]
            # definitional facts of points
        need=sorted(need);re={f:i for i,f in enumerate(need)}
        pts=sorted(set(x for f in need for x in (s.F[f][0],s.F[f][2]))|{0})
        rp={p:i for i,p in enumerate(pts)}
        return ([s.W[p] for p in pts],[(rp[s.F[f][0]],s.F[f][1],rp[s.F[f][2]],None if s.F[f][3] is None else [re[h] for h in s.F[f][3]]) for f in need],[rp[i] for i in live])
def check(c,rels):
    W,F,L=c
    R=set(x for w in rels for x in rots(list(w)))|{(0,0),(1,1),(2,2),()}
    for n,(i,g,j,p) in enumerate(F):
        if p is None:
            assert (i==0==j and g in(1,2)) or W[j]==(g,)+W[i]
        else:
            cur=j;w=[]
            for h in p:
                assert h<n
                a,e,b,_=F[h]
                if a==cur:cur=b
                elif b==cur:cur=a
                else: assert 0
                w.append(e)
            assert cur==i
            w=w[::-1]
            word=tuple(x for x in [g]+w if x!=3)
            assert word in R or tuple(x for x in w+[g] if x!=3) in R,(word)
    S=set(L);assert 0 in S
    act={}
    for i,g,j,_ in F: act[i,g,j]=act[j,g,i]=1
    for x in L:
        for g in range(3): assert any((x,g,y) in act for y in L)
    return len(L)
def D(i): return tuple(1+j%2 for j in range(i))
def word(ix): return sum(((0,)+D(i) for i in ix),())
def lst(x): return "["+", ".join(map(str,x))+"]"
def emit(name,c,rels,out):
    W,F,L=c
    out.append(f"def {name} : Cert where\n  rels := [{', '.join(lst(r) for r in rels)}]\n  words := [{', '.join(lst(w) for w in W)}]\n  facts := [" )
    rows=[]
    for n,(i,g,j,p) in enumerate(F):
        rows.append(f"({i}, {g}, {j}, {'none' if p is None else 'some '+lst([n-1-h for h in p])})")
    cur="    ";ls=[]
    for r in rows:
        if len(cur)+len(r)>97: ls.append(cur.rstrip());cur="    "
        cur+=r+", "
    ls.append(cur.rstrip().rstrip(","))
    out[-1]+="\n"+"\n".join(ls)+"]\n  live := "+lst(L)+"\n"
n=4;base=[(0,1)*3,(1,2)*n];out=[];names=[];seen=set()
for ix in itertools.product(range(2,2*n),repeat=3):
    if (3+sum(ix))%2 or ix in((3,3,3),(5,5,5),(7,7,7)): continue
    w=word(ix);cn=min(rots(list(w)))
    if cn in seen: continue
    seen.add(cn);t=TC(base+[w]);L=t.run();c=t.cert(L);assert check(c,base+[w])<=12
    nm="c%d%d%d"%ix;names.append(nm);emit(nm,c,base+[w],out)
pn=[]
for x,y in((3,5),(3,7),(5,7)):
    r=base+[word((x,)*3),word((y,)*3)];t=TC(r);L=t.run();c=t.cert(L);assert check(c,r)<=12
    nm="p%d%d"%(x,y);pn.append(nm);emit(nm,c,r,out)
head='''import EvenEight.Cert

/-! Certificates for the small groups, written by `lovasz/make_eight_certs.py`. Lean checks them in
`EvenEight/Few12.lean`, so nothing here has to be trusted. -/

namespace EvenEight

'''
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean', 'EvenEight', 'CertData.lean')
open(OUT, 'w').write(head+"\n".join(out)+"\n/-- one relation with three letters `a` -/\ndef one : List Cert := ["+", ".join(names)+"]\n\n/-- two relations -/\ndef pairs : List Cert := ["+", ".join(pn)+"]\n\nend EvenEight\n")

# --- a reflection r in D ∩ aDa that commutes with a and b, |bc| = m even ---
def setup(m):
    N=2*m
    def st(i,g): return (i+1)%N if g==1+i%2 else (i+N-1)%N
    def nf(w):
        i=0
        for g in w:i=st(i,g)
        return i
    R=D(m+1)  # (bc)^{m/2} b
    return N,nf,R
def run(m,bound):
    N,nf,R=setup(m)
    base=[(0,1)*3,(1,2)*m,(0,)+R+(0,)+R]
    good={0,1,m,m+1}
    def var(t,e):
        e1,e2,e3=e&1,e>>1&1,e>>2&1
        return (nf(R*e3+D(t[0])+R*e1),nf(R*e1+D(t[1])+R*e2),nf(R*e2+D(t[2])+R*e3))
    cs=[];index={};codes=[]
    for t in itertools.product(range(N),repeat=3):
        if t[0] in good or (sum(t))%2==0: codes.append(0);continue
        vs=[var(t,e) for e in range(8)]
        hit=None
        for e,v in enumerate(vs):
            w=word(v)
            if w in index: hit=(e,)+index[w];break
        if hit is None:
            best=None
            for e,v in enumerate(vs):
                try:
                    T=TC(base+[word(v)],limit=2000);L=T.run();c=T.cert(L);k=check(c,base+[word(v)])
                    if best is None or len(c[1])<best[0]: best=(len(c[1]),k,e,v,c)
                except OverflowError: pass
            assert best and best[1]<=bound,(t,best and best[:4])
            ci=len(cs);w=word(best[3]);cs.append((best[3],best[4],base+[w]))
            for k in range(len(w)):
                index.setdefault(w[k:]+w[:k],(ci,k,0))
                r=w[::-1];index.setdefault(r[k:]+r[:k],(ci,k,1))
            hit=(best[2],)+index[w]
        e,ci,k,rev=hit
        codes.append(e+8*(rev+2*(k+64*ci)))
    print(m,len(cs),sum(len(c[1][1]) for c in cs),len(codes))
    return cs,codes
def wrap(items,ind="    "):
    cur=ind;ls=[]
    for r in items:
        if len(cur)+len(r)>97: ls.append(cur.rstrip());cur=ind
        cur+=r+", "
    ls.append(cur.rstrip().rstrip(","));return "\n".join(ls)
def emit(m,b):
    cs,codes=run(m,b);N=2*m;out=[]
    for i,(t,(W,F,L),rels) in enumerate(cs):
        out.append(f"def r{m}_{i} : Cert where\n  rels := [{', '.join(lst(r) for r in rels)}]\n  words := [\n{wrap([lst(w) for w in W])}]\n  facts := [\n"+wrap([f"({i}, {g}, {j}, {'none' if p is None else 'some '+lst([n-1-h for h in p])})" for n,(i,g,j,p) in enumerate(F)])+f"]\n  live := {lst(L)}\n")
    out.append(f"/-- the certificates for `|bc| = {m}` -/\ndef rs{m} : List Cert := [\n"+wrap([f"r{m}_{i}" for i in range(len(cs))])+"]\n")
    for i in range(N):
        rows=[lst(codes[(i*N+j)*N:(i*N+j+1)*N]) for j in range(N)]
        if i in(0,1,m,m+1): out.append(f"def k{m}_{i} : List (List ℕ) := []\n")
        else: out.append(f"def k{m}_{i} : List (List ℕ) := [\n"+",\n".join(wrap([r[1:-1]],"    [").replace("    [","    [")+"]" if len(r)<90 else "    ["+wrap(r[1:-1].split(", "),"      ").lstrip()+"]" for r in rows)+"]\n")
    out.append(f"/-- which certificate settles which relation, for `|bc| = {m}` -/\ndef ks{m} : List (List (List ℕ)) := [\n"+wrap([f"k{m}_{i}" for i in range(N)])+"]\n")
    return "\n".join(out)
def write(ms,path,lean='EvenEight/Turn.lean',ns='EvenEight',op=''):
    head='''import EvenEight.Cert

/-! Certificates for a reflection in `D ∩ aDa`, written by `lovasz/make_eight_certs.py`. Lean checks them in
`%s`, so nothing here has to be trusted. -/

namespace %s

%s''' % (lean,ns,op)
    open(path,'w').write(head+"\n".join(emit(m,b) for m,b in ms)+f"\nend {ns}\n")
write([(8, 1)], os.path.join(os.path.dirname(OUT), 'TurnData.lean'))
write([(6, 9)], os.path.join(os.path.dirname(OUT), '..', 'ReflSmall', 'Data.lean'), 'ReflSmall/Main.lean', 'ReflSmall',
    'open EvenEight (Cert)\n\n')
