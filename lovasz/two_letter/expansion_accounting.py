# own test of the inequality before (*) of EXPANSION.md, all block types: T >= lam-2 - sum(d_Q - E_Q/2m), and of the edge bound of section 4
import random,sys
from fractions import Fraction as Q
from collections import Counter,defaultdict
rnd=random.Random(int(sys.argv[1]))
def mul(x,y): return tuple(y[i] for i in x)
def group(M):  # (Z_M)^2:S3-type groups: a,b,c affine maps; elements (matrix perm of 3 coords sum 0, translation)
    pass
def build(M,ta,tb,tc,pc):
    # coordinates x in (Z_M)^3 ; element = (perm p, vector t, sign) acting x -> p(x)+t ; a=(01),b=(12)
    pa,pb=(1,0,2),(0,2,1)
    def comp(g,h): # g then h
        p,t,s=g;q,u,r=h
        return (tuple(p[q[i]] for i in range(3)),tuple((r*t[q[i]]+u[i])%M for i in range(3)),s*r)
    a=(pa,ta,-1);b=(pb,tb,-1);c=(pc,tc,-1)
    return a,b,c,comp
def tryg():
    M=rnd.choice([3,4,5,6,7,8,9,10,12]); r=lambda:tuple(rnd.randrange(M) for _ in range(3))
    pc=rnd.choice([(0,1,2),(1,0,2),(0,2,1),(2,1,0)])
    a,b,c,co=build(M,r(),r(),r(),pc); e=((0,1,2),(0,0,0),1)
    if co(a,a)!=e or co(b,b)!=e or co(c,c)!=e or a==b: return
    ab=co(a,b)
    if co(ab,co(ab,ab))!=e: return
    ix={e:0};el=[e]
    for g in el:
        for s in(a,b,c):
            h=co(g,s)
            if h not in ix: ix[h]=len(el);el.append(h)
            if len(el)>6000: return
    bc=co(b,c);D=[e];x=bc
    while x!=e: D.append(x);x=co(x,bc)
    m=len(D)
    if m<6 or a in D: return
    D+= [co(x,b) for x in D]
    Ds=set(D)
    if sum(co(co(a,x),a) in Ds for x in D)!=1: return
    pt={};n=0
    for g in el:
        if g not in pt:
            for d in D: pt[co(g,d)]=n
            n+=1
    if n%2: return
    tr=set()
    ba=co(b,a)
    for g in el: tr.add(frozenset((pt[g],pt[co(g,a)],pt[co(g,ba)])))
    if any(len(t)<3 for t in tr) or len(tr)!=len(el)//6: return
    return m,n,[tuple(t) for t in tr]
stat=Counter();bad=0;tight=0;pos=Counter()
import time;t0=time.time();ng=0
while time.time()-t0<float(sys.argv[2]):
    g=tryg()
    if not g: continue
    m,v,tr=g;ng+=1
    if ng>400: pass
    at=defaultdict(list);nb=[set() for _ in range(v)]
    for i,t in enumerate(tr):
        for p in t: at[p].append(i);nb[p]|=set(t)-{p}
    if any(len(x)!=2*m for x in nb): print('deg');continue
    for _ in range(12):
        lam=rnd.choice([2,2,4,6]);S=set(rnd.sample(range(v),min(lam,v//2//2*2)));lam=len(S);n=max(2,max(len(nb[p]&S) for p in range(v)))
        if 3*n>m or lam%2: continue
        for _ in range(12):
            free=[p for p in range(v) if p not in S];rnd.shuffle(free)
            mode=rnd.random();Zs=set()
            if mode<.7: # keep a small closed-ish set outside Y0, everything else in Y0 (gives blocks without Y0)
                size=rnd.choice([3,4,5,6,7,8,10]);
                Z=[free[0]]
                while len(Z)<min(size,len(free)):
                    t=tr[rnd.choice(at[rnd.choice(Z)])]
                    for p in t:
                        if p not in S and p not in Z: Z.append(p)
                keep=Z
                E=[p for p in free if p not in keep] if rnd.random()<.8 else [p for p in free if p not in keep and rnd.random()<.5]
            else:
                keep=None;E=free[:rnd.choice([0,0,1,2,5])]
            Es=set(E);rest=[p for p in free if p not in Es];part={p:0 for p in S|Es};P=[S|Es]
            i=0;rnd.shuffle(rest)
            pb=rnd.choice([0,.1,.4])
            while i<len(rest):
                k=1
                if rnd.random()<pb:k=rnd.choice([2,2,3,4,5])
                q=set(rest[i:i+k]);i+=k
                for p in q: part[p]=len(P)
                P.append(q)
            # blocks: closure
            B=[]
            for t in tr:
                q={part[p] for p in t}
                if len(q)==3: B.append(q)
            ch=True;own={}
            # merge blocks sharing >=2 parts
            while ch:
                ch=False;pr={};N=[]
                par=list(range(len(B)))
                def f(x):
                    while par[x]!=x:par[x]=par[par[x]];x=par[x]
                    return x
                for j,q in enumerate(B):
                    L=sorted(q)
                    for x in range(len(L)):
                        for y in range(x+1,len(L)):
                            k=(L[x],L[y])
                            if k in pr and f(pr[k])!=f(j): par[f(j)]=f(pr[k]);ch=True
                            pr.setdefault(k,j)
                mm=defaultdict(set)
                for j,q in enumerate(B): mm[f(j)]|=q
                B=list(mm.values())
            T=v-2*len(P)+sum(2*((len(q)-1)//2) for q in B)
            pairblock={}
            for j,q in enumerate(B):
                L=sorted(q)
                for x in range(len(L)):
                    for y in range(x+1,len(L)): pairblock[L[x],L[y]]=j
            inb=[None]*len(tr);q_=Counter();tQ=Counter();al=Counter()
            for i_,t in enumerate(tr):
                w=[part[p] for p in t];s=set(w)
                if len(s)==3: L=sorted(s);inb[i_]=pairblock[L[0],L[1]];[tQ.update([(y,inb[i_])]) for y in s]
                elif len(s)==2:
                    h=max(s,key=w.count);q_[h]+=1
            blocks_at=defaultdict(list)
            for j,q in enumerate(B):
                for y in q: blocks_at[y].append(j)
            des={}
            for y in range(1,len(P)):
                if len(P[y])==1 and blocks_at[y]:
                    p=next(iter(P[y]));des[p]=next((j for j in blocks_at[y] if 0 in B[j]),blocks_at[y][0])
            # share of a pair: rest computed exactly
            share={}
            c=Q(n,2*m-n)
            for y in range(1,len(P)):
                k=len(P[y])
                if k==2 and blocks_at[y]: share[y,blocks_at[y][0]]=-(1+c)*Q(q_[y],m)
                if k>=4:
                    for j in blocks_at[y]: share[y,j]=Q(2,5)*Q(tQ[y,j],m)
            tot=Q(0)
            for j,q in enumerate(B):
                Z=[next(iter(P[y])) for y in q if y and len(P[y])==1];Zs=set(Z);big=[y for y in q if y and len(P[y])>1]
                C=0;Eq=0
                for z in Z:
                    for i_ in at[z]:
                        if inb[i_]==j: continue
                        o=[p for p in tr[i_] if p!=z]
                        if des[z]==j and all(part[p]==0 for p in o): continue
                        C+=1
                    if des[z]==j: Eq+=len(nb[z]&Es)
                pa=1-len(q)%2;d=pa-Q(C,m)-sum(1+share.get((y,j),0) for y in big)+(0 if 0 in q else 1)
                tot+=d-Q(Eq,2*m)
                typ=('Y0' if 0 in q else '--','even' if pa else 'odd',len(big));stat[typ]+=1
                if d>Q(Eq,2*m): pos[typ]+=1
                sig=sum(len(nb[z]&S) for z in Z);ez=sum(len(nb[z]-Zs) for z in Z);
                other=sum(len(nb[z]&P[y]) for z in Z for y in big)
                if ez>sig+Eq+2*C+other: bad+=1;print('EDGE BOUND')
            if T<lam-2-tot: bad+=1;print('VIOLATION',T,lam,float(tot),m,v)
            if T==lam-2-tot: tight+=1
            stat['cases']+=1
print('groups',ng,'bad',bad,'tight',tight);
for k,x in sorted(stat.items(),key=str): print(k,x,'positive',pos[k])
