# central extensions G in Q x Dih_n (n odd, prime to mbar): Theorem C of VERTEX_LINK.md, followed literally, final cycle walked.
import sys, random
from math import gcd
random.seed(1); P=2**31-1
def test(line,n2):
    t=list(map(int,line.split())); mb,n=t[:2]; pa,pb,pr=[t[2+i*n:2+(i+1)*n] for i in range(3)]
    mul=lambda p,q:[q[x] for x in p]
    pc=pr
    for x in (pb,pr,pb,pr): pc=mul(pc,x)
    # Dih_n2: a,b -> x->-x ; c -> x->1-x
    s=[(-x)%n2 for x in range(n2)]; s2=[(1-x)%n2 for x in range(n2)]
    gen=[tuple(p+[n+x for x in q]) for p,q in ((pa,s),(pb,s),(pc,s2))]
    e=tuple(range(n+n2)); idx={e:0}; L=[e]; C=[]
    for g in L:
        row=[]
        for q in gen:
            h=tuple(q[x] for x in g)
            if h not in idx: idx[h]=len(L); L.append(h)
            row.append(idx[h])
        C.append(row)
        if len(L)>60000: return
    A=[r[0] for r in C];B=[r[1] for r in C];Cc=[r[2] for r in C]; G=len(L)
    col=[None]*G; col[0]=0; st=[0]
    while st:
        g=st.pop()
        for h in C[g]:
            if col[h] is None: col[h]=1-col[g]; st.append(h)
            elif col[h]==col[g]: return
    pt=[None]*G; v=0
    for g in range(G):
        if pt[g] is None:
            h=g
            while pt[h] is None: pt[h]=v; h=B[h]; pt[h]=v; h=Cc[h]
            m=0
            v+=1
    if v%2: return
    m=1; h=Cc[B[0]]
    while h: h=Cc[B[h]]; m+=1
    N={}; adj=[set() for _ in range(v)]
    for g in range(G): adj[pt[g]].add(pt[A[g]])
    if len(adj[0])!=mb or m%mb: return
    tw=[u for u in range(1,v) if adj[u]==adj[0]]
    if tw: return
    # face <a,c> from 0
    nb=[[B[g],Cc[g]] for g in range(G)]
    def rep(g,o,w):
        nb[g][nb[g].index(o)]=w
    k=0;S=[]; l=0; fa=[]
    while True:
        y=A[k]; z=Cc[y]; fa.append((k,y)); S.append(pt[z]); l+=1; k=z
        if k==0: break
    rem=[(y,Cc[y]) for _,y in fa]
    for y,z in rem: rep(y,z,A[y]); rep(z,y,A[z])
    def cyc():
        cl=[None]*G;c=0
        for g in range(G):
            if cl[g] is None:
                st=[g];cl[g]=c
                while st:
                    x=st.pop()
                    for y in nb[x]:
                        if cl[y] is None: cl[y]=c; st.append(y)
                c+=1
        return cl,c
    SS=set(S); cl,_=cyc(); g_=len({cl[x] for x in range(G) if pt[x] in SS})
    # w: common neighbour of S; hexagons
    ws=[u for u in range(v) if adj[u]==SS]
    if len(ws)!=1: return
    w=ws[0]
    def hexa(g): return [g,A[g],B[A[g]],A[B[A[g]]],B[A[B[A[g]]]],A[B[A[B[A[g]]]]]]
    allh={}
    for g in range(G):
        H=hexa(g); allh[min(H)]=H
    def toggle(H):
        for x in H: rep(x,B[x],A[x])
    # g_>1: join S classes through w while possible
    Hw=[H for H in allh.values() if w in {pt[x] for x in H}]
    def three(H):
        c3={cl[x] for x in H}; return len(c3)==3
    used=0
    if g_>1:
        while True:
            cl,_=cyc(); r=[H for H in Hw if three(H)]
            if not r or used==(g_-1)//2: break
            toggle(r[0]); used+=1
        cl,_=cyc()
        left=len({cl[x] for x in range(G) if pt[x] in SS or pt[x]==w})
        if left!=2: print("mb",mb,"n",n2,"|G|",G,"m",m,"l",l,"g",g_,"-> classes not joinable through w, cycles left on N[w]:",left); return
    # x-part at a point z0 of S : hexagons over (z0,x,x'), (z0,x',x'')
    Z0=S[0]; tri={}
    for H in allh.values(): tri.setdefault(frozenset(pt[x] for x in H),[]).append(H)
    ts=[T for T in tri if Z0 in T and len(T&(SS|{w}))==1]
    ok=False; base=[list(x) for x in nb]
    for _ in range(4000):
        T1,T2=random.sample(ts,2)
        if len(T1&T2)!=2: continue
        nb=[list(x) for x in base]; toggle(random.choice(tri[T1])); toggle(random.choice(tri[T2]))
        if g_==1: toggle(random.choice(Hw))
        Z=SS|{w}|T1|T2; cl,_=cyc()
        if len({cl[x] for x in range(G) if pt[x] in Z})==1: ok=True;break
    if not ok: print("mb",mb,"n",n2,"local part not found"); return
    # forest by random greedy with skew-form
    ix={}; 
    for u in range(v):
        ix[u]=0 if u in Z else len([1 for q in ix.values() if q])+1
    Nn=v-len(Z); T3=[T for T in tri if len(T&Z)<=1]
    M=[[0]*(2*Nn) for _ in range(Nn)]
    for T in T3:
        q=[ix[x] for x in T]; wt=random.randrange(P)
        for i in range(3):
            s_,u_=q[i],q[(i+1)%3]
            if s_ and u_: M[s_-1][u_-1]=(M[s_-1][u_-1]+wt)%P; M[u_-1][s_-1]=(M[u_-1][s_-1]-wt)%P
    for i in range(Nn): M[i][Nn+i]=1
    for c in range(Nn):
        q=next((i for i in range(c,Nn) if M[i][c]),None)
        if q is None: print("no forest"); return
        M[c],M[q]=M[q],M[c]; iv=pow(M[c][c],P-2,P); M[c]=[x*iv%P for x in M[c]]
        for i in range(Nn):
            if i!=c and M[i][c]: f=M[i][c]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[c])]
    D=[[0]*(Nn+1)]+[[0]+M[i][Nn:] for i in range(Nn)]; F=0
    random.shuffle(T3)
    for T in T3:
        a_,b_,c_=[ix[x] for x in T]; al=[(r[b_]-r[a_])%P for r in D]; be=[(r[c_]-r[a_])%P for r in D]
        val=(al[c_]-al[a_])%P # D(gamma-a, b-a)
        val=(D[b_][c_]-D[b_][a_]-D[a_][c_]+D[a_][a_])%P
        if not val: continue
        iv=pow(val,P-2,P)
        D=[[ (D[i][j]-al[i]*iv*be[j]+be[i]*iv*al[j])%P for j in range(Nn+1)] for i in range(Nn+1)]
        toggle(random.choice(tri[T])); F+=1
    cl,c=cyc(); print("mb",mb,"n",n2,"|G|",G,"v",v,"m",m,"l",l,"g",g_,"forest",F,"of",Nn//2,"cycles at end",c,"HAMILTON" if c==1 else "FAIL")
done=set()
for f in sys.argv[1:]:
    for line in open(f):
        t=line.split(); 
        if t[0] not in('8','10','14'): continue
        for n2 in (3,5,7,9,13):
            if gcd(n2,int(t[0]))>1: continue
            key=(t[0],n2)
            if key in done: continue
            import io
            out=io.StringIO(); so=sys.stdout; sys.stdout=out
            try: test(line,n2)
            finally: sys.stdout=so
            if out.getvalue(): print(out.getvalue(),end=''); sys.stdout.flush(); done.add(key)
