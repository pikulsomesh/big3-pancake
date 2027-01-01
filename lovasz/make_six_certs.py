"""Certificates for the folder lean/EvenSix (a point with six neighbours, |bc| = 3 |D meet aDa|).

Usage: python3 make_six_certs.py lean/EvenSix/Data.lean

Coset enumeration with a log of every deduction. Letters: a, b, c = 0, 1, 2. Lean checks the output, so nothing
here has to be trusted."""
import sys, itertools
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
AB=(0,1)*3;Z=(1,2)*3
L=lambda s:tuple('abc'.index(x) for x in s)
class TS(TC):
    """over the trivial subgroup, with a path of points first"""
    def __init__(s,rels,path=(),limit=6000):
        s.W=[()];s.F=[];s.t=[{}];s.par=[0];s.limit=limit;s.ef={}
        s.R=sorted(set(x for w in rels for x in rots(list(w))),key=lambda x:(len(x),x))
        x=0
        for g in path: x=s.define(x,g)
def chk(c,rels):
    W,F,Lv=c;R=set(x for w in rels for x in rots(list(w)))|{(0,0),(1,1),(2,2),()}
    for n,(i,g,j,p) in enumerate(F):
        if p is None: assert W[j]==(g,)+W[i] and j
        else:
            cur=j;w=[]
            for h in p:
                assert h<n
                a,e,b,_=F[h]
                cur=b if a==cur else a if b==cur else 1/0
                w.append(e)
            assert cur==i
            assert tuple(x for x in [g]+w[::-1] if x!=3) in R
def need(s,ids):
    st=list(ids);nd=set()
    while st:
        f=st.pop()
        if f in nd: continue
        nd.add(f);st+=s.F[f][3] or []
    return nd
def prove2(rels,W,goal,path=(),lim=20000,shortmax=99):
    s=TS(rels+[W],path,lim);SR=[w for w in s.R if len(w)<len(W) and len(w)<=shortmax];LR=[w for w in s.R if len(w)>shortmax]
    def closed():
        cur=0;ids=[]
        for g in goal[::-1]:
            while s.par[cur]!=cur: ids.append(s.ef[cur]);cur=s.par[cur]
            if g not in s.t[cur]: return
            cur,f=s.t[cur][g];ids.append(f)
        while s.par[cur]!=cur: ids.append(s.ef[cur]);cur=s.par[cur]
        return ids if cur==0 else None
    x=0
    while x<len(s.W):
        for w in SR:
            if s.par[x]!=x: break
            s.scan(x,w,True)
        ch=True
        while ch:
            n=len(s.F)
            for w in LR:
                s.scan(0,w,False)
            ch=len(s.F)>n
        r=closed()
        if r is not None: return s,r
        x+=1
def lst(x): return "["+", ".join(map(str,x))+"]"
def emit(name,c,rels,out):
    W,F,Lv=c
    rows=[f"({i}, {g}, {j}, {'none' if p is None else 'some '+lst([n-1-h for h in p])})" for n,(i,g,j,p) in enumerate(F)]
    def wrap(rows,ind="    "):
        ls=[];cur=ind
        for r in rows:
            if len(cur)+len(r)>108 and cur.strip(): ls.append(cur.rstrip());cur=ind
            cur+=r+", "
        ls.append(cur.rstrip().rstrip(","));return "\n".join(ls)
    out.append(("set_option maxRecDepth 100000 in\n" if len(F)>300 else "")+f"def {name} : Cert where\n  rels := [\n{wrap([lst(r) for r in rels])}]\n  words := [\n{wrap([lst(w) for w in W])}]\n  facts := [\n{wrap(rows)}]\n  live := {lst(Lv)}\n")
WA=L('abcacbcbcabacbabcababacbabcbacbcbcabcbacbcababac');WB=L('acacbabcbacbcbcabcabcabacbcabacbacbacbcbcabcbabc')
RA,RB=word((2,3,4)),word((2,4,5))
out=[];names=[];seen={min(rots(list(R))) for R in(RA,RB)}
for ix in itertools.product(range(2,6),repeat=3):
    if (3+sum(ix))%2==1 or ix in((3,3,3),(5,5,5)): continue
    w=word(ix);cn=min(rots(list(w)))
    if cn in seen: continue
    seen.add(cn);t=TC([AB,Z,w]);lv=t.run();c=t.cert(lv);k=check(c,[AB,Z,w]);print(ix,k);assert k<=3
    nm="d%d%d%d"%ix;names.append(nm);emit(nm,c,[AB,Z,w],out)
def goal(nm,rl,W,G,path):
    s,ids=prove2(rl,W,G,path,3000,47)
    nd=sorted(need(s,ids));re={f:i for i,f in enumerate(nd)}
    pts=sorted({x for f in nd for x in (s.F[f][0],s.F[f][2])}|{0});rp={p:i for i,p in enumerate(pts)}
    F=[(rp[s.F[f][0]],s.F[f][1],rp[s.F[f][2]],None if s.F[f][3] is None else [re[h] for h in s.F[f][3]]) for f in nd]
    c=([s.W[p] for p in pts],F,[0]);chk(c,rl+[W]);emit('z'+nm,c,rl+[W],out)
    print('z',nm,len(F))
    out.append(f"/-- the path that shows that a word fixes the first point -/\ndef g{nm} : List ℕ := {lst([len(F)-1-re[f] for f in ids])}\n")
r=[AB,Z,word((3,)*3),word((5,)*3)];t=TC(r);lv=t.run();c=t.cert(lv);print('pair',check(c,r));emit('d35',c,r,out)
for nm,R,W in (('A',RA,WA),('B',RB,WB)):
    r1=[AB,Z,R];best=None
    s=TS(r1,W[:47]);lv=s.run();c=s.cert(lv);chk(c,r1);assert lv==list(range(48))==c[2];assert c[0][:48]==[tuple(W[:i][::-1]) for i in range(48)]
    print('Q',nm,len(c[1]));emit('q'+nm,c,r1,out)
    cur=0;pth=[]
    for g in W:
        h,(i,_,j,_)=next((h,f) for h,f in enumerate(c[1]) if f[1]==g and cur in (f[0],f[2]) and f[0] in c[2] and f[2] in c[2])
        pth.append(len(c[1])-1-h);cur=j if cur==i else i
    assert cur==0
    out.append(f'/-- the path of the closed walk -/\ndef c{nm} : List ℕ := {lst(pth)}\n')
    r2=[AB,(0,)+Z+(0,)+Z]+[(x,)+R+(x,)+R for x in (0,1,2)]
    goal(nm,r2,W,Z,W[:47])
    out.append(f"/-- the closed walk -/\ndef w{nm} : List ℕ := {lst(W[::-1])}\n")
head='''import EvenEight.Cert

/-! Certificates for six neighbours, written by `lovasz/make_six_certs.py`. Lean checks them in
`EvenSix/Cert.lean` and `EvenSix/Turn.lean`, so nothing here has to be trusted. -/

namespace EvenSix

open EvenEight (Cert)

'''
open(sys.argv[1],'w').write(head+"\n".join(out)+"\n/-- the groups with at most three points -/\ndef small : List Cert := ["+", ".join(names)+"]\n\nend EvenSix\n")
