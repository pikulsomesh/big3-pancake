# LOOP_SURFACE.md: families of disjoint alternating loops on alternating 2m-cycles, any number of visits to a point.
# Compares the number of cycles left (by walking) with 1 + corank of the F2 intersection form of the surface.
import random, sys
from collections import Counter
R=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1);T=Counter();n=0
def rank(M):
    M=M[:];r=0
    while M:
        x=M.pop()
        if x:
            r+=1;l=x&-x;M=[y^x if y&l else y for y in M]
    return r
while n<20000:
    m=R.randint(4,9);v=R.randint(1,7);col=[R.randint(0,1) for _ in range(v)]
    used={p:set() for p in range(v)};visits=[]
    for _ in range(R.randint(1,3)*v):
        p=R.randrange(v);e=R.randrange(2*m);q={e,(e+1)%(2*m)}
        if not q&used[p]: used[p]|=q;visits.append((p,e))
    for p in range(v):
        if not used[p]: visits.append((p,R.randrange(2*m)))
    R.shuffle(visits);r=len(visits);L=R.randint(1,min(3,r))
    cuts=sorted(R.sample(range(1,r),L-1))+[r];loops=[];s=0
    for c in cuts: loops.append(list(range(s,c)));s=c
    # connected?
    f=list(range(v+L))
    def g(x):
        while f[x]!=x:x=f[x]
        return x
    for i,w in enumerate(loops):
        for j in w:f[g(v+i)]=g(visits[j][0])
    if len({g(x) for x in range(v+L)})>1: continue
    n+=1
    N={(p,i):[(p,(i-1)%(2*m)),(p,(i+1)%(2*m))] for p in range(v) for i in range(2*m)};end=[]
    for p,e in visits:
        x,y=(p,e),(p,(e+1)%(2*m));N[x].remove(y);N[y].remove(x);end.append((x,y) if (col[p]+e)%2==0 else (y,x))
    for w in loops:
        for i,j in enumerate(w):
            a=end[j][1];b=end[w[(i+1)%len(w)]][0];N[a].append(b);N[b].append(a)
    seen=set();cyc=0
    for s in N:
        if s in seen: continue
        cyc+=1;st=[s]
        while st:
            z=st.pop()
            if z not in seen: seen.add(z);st+=N[z]
    # intersection form: fundamental cycles of the bipartite graph loops--points (edges = visits); at each disc a cycle is a
    # chord, two chords cross if interlaced; shared ends are pushed off along the loop disc, consistently on both sides
    sg=[1 if (col[p]+e)%2==0 else -1 for p,e in visits]   # letter at the visit, relative to the point's disc
    ordL={j:(i,k) for i,w in enumerate(loops) for k,j in enumerate(w)}
    par={};tree=set();q=[v];par[v]=None
    while q:
        x=q.pop()
        for j,(p,e) in enumerate(visits):
            y=v+ordL[j][0]
            for s,t in((p,y),(y,p)):
                if s==x and t not in par: par[t]=(x,j);tree.add(j);q.append(t)
    def path(x):
        o=[]
        while par[x]: o.append((x,par[x][1],par[x][0]));x=par[x][0]
        return o
    cy=[]
    for j,(p,e) in enumerate(visits):
        if j in tree: continue
        A,B=path(p),path(v+ordL[j][0])
        while A and B and A[-1]==B[-1]:A.pop();B.pop()
        cy.append([j]+[z[1] for z in A]+[z[1] for z in B])
    def chords(c):
        at={}
        for j in c:
            at.setdefault(visits[j][0],[]).append(j);at.setdefault(v+ordL[j][0],[]).append(j)
        return at
    ch=[chords(c) for c in cy]
    def cross(c1,c2,same):
        # position on the edge: curve 1 at 0, curve 2 at +h in the direction b->w of the loop disc, h = +1 or -1 chosen
        # per edge; for one curve and its push-off h must be constant along the curve up to sign, the last edge may cross
        J=[j for j in c1 if j in c2];h={}
        flip=0
        if same:
            # carry the push-off around the closed curve
            # (side of the curve is kept along chords); count one crossing if it comes back on the other side
            adj=c1;at=chords(c1);j=c1[0];h[j]=1;x=visits[j][0];cur=j
            while True:
                a,b=at[x];nx=b if a==cur else a
                # sides: at a disc with chord cur-nx the push-off stays on one side: opposite directions on the boundary
                s=h[cur]*(sg[cur] if x<v else 1);t=-s*(sg[nx] if x<v else 1)
                if nx==j: return int(t!=h[j])
                h[nx]=t;cur=nx;x=(v+ordL[nx][0]) if x<v else visits[nx][0]
        for j in J:h[j]=1
        tot=0
        a1,a2=chords(c1),chords(c2)
        for x in a1:
            if x not in a2: continue
            def pos(j,off):
                k=visits[j][1]*10 if x<v else ordL[j][1]*10
                return k+(off*(sg[j] if x<v else 1))
            p,q=sorted(pos(j,0) for j in a1[x]);y=[p<pos(j,h[j] if j in h else 0)<q for j in a2[x]]
            tot+=y[0]!=y[1]
        return tot&1
    k=len(cy);M=[sum(cross(cy[i],cy[j],i==j)<<j for j in range(k)) for i in range(k)]
    sym=all((M[i]>>j&1)==(M[j]>>i&1) for i in range(k) for j in range(k))
    T['form symmetric',sym]+=1;T['cycles = 1 + corank',cyc==1+k-rank(M)]+=1;T['cycles',cyc]+=1
for x in sorted(T.items(),key=str):print(*x)
