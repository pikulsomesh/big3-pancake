# step3.py: the numbers of section 7 of ORDER5.md. Reads in/sets.in (sets of 3- and 4-letter relations that may hold together).
# A: points at distance <=2 and their coincidences, by exact matrices over Z[phi]. B: the same by rewriting words. The two must agree.
import itertools,sys
D=[('bc'*k+b) for k in range(5) for b in('','b')]
# the elements of D as permutations of 10 vertices of a decagon: g -> (rotation, reflected)
def dn(w):
    r,s=0,0                      # element (bc)^r b^s
    for ch in w:
        # right multiplication: b: s^=1 ; c = b*(bc): (bc)^r b^s b (bc)
        if ch=='b':s^=1
        else:
            s^=1;r=(r+(1 if s==0 else -1))%5
    return r,s
name={dn(d):d for d in D};assert len(name)==10
dm=lambda x,y:name[dn(x+y)];di=lambda x:name[dn(x[::-1])]
assert dn('bc'*5)==dn('')==dn('cc')
# exact matrices
mu=lambda x,y:(x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
O,I,F=(0,0),(1,0),(0,1);q=[[O,I,F],[I,O,F],[F,F,O]]
def act(w,v):                    # apply the word w (a matrix product) to the column vector v
    v=list(v)
    for ch in reversed(w):
        i='abc'.index(ch);s=(-v[i][0],-v[i][1])
        for j in range(3):
            if j!=i:u=mu(q[i][j],v[j]);s=(s[0]+u[0],s[1]+u[1])
        v[i]=s
    return tuple(v)
v0=((6,-2),(6,2),(0,6));assert act('b',v0)==v0==act('c',v0)!=act('a',v0)   # its stabiliser is D
paths=['']+[d+'a' for d in D]+[d+'a'+e+'a' for d in D for e in D if e not in('','b')]   # 1+10+80
img=[act(u,v0) for u in paths];idx={x:i for i,x in enumerate(img)};assert len(idx)==91
def pairsA(rel):
    # u_i D = u_j D in G because of one conjugate w r^(+-1) w^-1 : apply it to the points. w = path * d, at most 2 letters a
    P=set()
    for u in paths:
        for d in D:
            w=u+d;W=w[::-1]
            back=[act(W,x) for x in img]
            for r in(rel,rel[::-1]):
                for i,x in enumerate(back):
                    j=idx.get(act(w,act(r,x)))
                    if j is not None and j!=i:P.add((min(i,j),max(i,j)))
    return P
def parts(w):                    # cyclic word -> list of D-parts y1..yk of a y1 a y2 ...
    s=w.split('a');s[0]=s[-1]+s[0];s=s[:-1];return s[1:]+s[:1]
def reduce(y):                   # cyclic reduction: a.a=1, aba=bab, acaca=cacac
    y=[name[dn(x)] for x in y];ch=True
    while ch and len(y)>1:
        ch=False;k=len(y)
        for i in range(k):
            y=y[1:]+y[:1]
            if y[0]=='' and k>=2:
                y=[dm(y[-1],y[1])]+y[2:-1] if k>2 else [dm(y[1],'')];y=y if k>2 else ['X'];ch=k>2;break
            if y[0]=='b' and k>2:y=[dm(y[1],'')]+y[2:] ;y[0]=dm('b',y[0]);y[-1]=dm(y[-1],'b');ch=True;break
            if k>3 and y[0]=='c' and y[1]=='c':
                y=['c',dm('c',y[2])]+y[3:];y[-1]=dm(y[-1],'c');ch=True;break
        if y==['X']:return ()
    return tuple(y)
def canon(y):
    y=tuple(y);z=tuple(di(x) for x in y[::-1]);return min([y[i:]+y[:i] for i in range(len(y))]+[z[i:]+z[:i] for i in range(len(y))])
def pairsB_all():                # for every pair of points and closing element d: the class of the closed word
    R={}
    for i,j in itertools.combinations(range(91),2):
        for d in D:
            w=paths[i][::-1]+paths[j]+d     # u_i^-1 u_j d = 1
            if len(w)%2:continue
            y=parts(w);c=reduce(y)
            if len(c)>=3:R.setdefault(canon(c),set()).add((i,j))
    return R
def classes(P):
    f=list(range(91))
    def g(x):
        while f[x]!=x:x=f[x]
        return x
    for i,j in P:f[g(i)]=g(j)
    return [g(i) for i in range(91)]
mate={d:dm(d,'b') for d in D};half=[d for d in D if D.index(d)<D.index(mate[d])];assert len(half)==5
nr={d:1+i for i,d in enumerate(D)};two={d:[paths.index(d+'a'+e+'a') for e in D if e not in('','b')] for d in D}
def table(cl):                   # G(z,beta): least 1+d+d^2-2beta... minus loss, over sets A of exits with z empty and beta full pairs
    G={};near={cl[nr[d]] for d in D}
    for S in range(1024):
        A=[d for i,d in enumerate(D) if S>>i&1];AS=set(A)
        k=[(h in AS)+(mate[h] in AS) for h in half];z=k.count(0);b=k.count(2);d=len(A);mult={}
        for x in A:
            for t in two[x]:mult[cl[t]]=mult.get(cl[t],0)+1
        inA={cl[nr[x]] for x in A};loss=0
        for t,c in mult.items():
            if t==cl[0] or t in inA:loss+=c
            elif t in near:continue       # this point is not in B
            else:loss+=c-1
        two_paths=d*d-sum(c*c for c in k)
        G[z,b]=min(G.get((z,b),10**9),1+d+two_paths-loss)
    return G
if __name__=='__main__':
    B=pairsB_all();can=lambda r:canon(reduce(parts(r)));memo={}
    print('classes of closed words of 3 or 4 letters from pairs of points at distance <= 2:',{k:sum(len(c)==k for c in B) for k in(3,4)})
    nmax={1:2,2:8,3:15,4:22}
    # size bound: N=2n, 5N^2 <= 4P sum_j (N-b_j)+, P<=8f, b_0=1, b_1=11, b_2 as computed, b_j>=max(b_2, b_2(j+2)/5) for j>=3 (checked up to N=600; beyond: text)
    def size(f,b2):
        L=[]
        for n in range(1,301):
            N=2*n;s=0
            for j in range(4000):
                b=(1,11,b2)[j] if j<3 else max(b2,b2*((j+1)//5+1) if j>=5 else b2)
                if j>5 and b>=N:break
                s+=max(0,N-b)
            if 5*N*N<=32*f*s:L.append(n)
        return L
    for ln in open('in/sets.in'):
        ln=ln.strip();S=[] if ln=='none' else ln.split(' & ')
        for r in S:
            if r not in memo:
                a=pairsA(r);b=B.get(can(r),set());memo[r]=(a,b)
        PA=set().union(*[memo[r][0] for r in S]);PB=set().union(*[memo[r][1] for r in S]);cA,cB=classes(PA),classes(PB)
        same=len(set(zip(cA,cB)))==len(set(cA))==len(set(cB))
        G=table(cA);b2=len(set(cA));assert len({cA[nr[d]] for d in D})==10
        for f in range(1,5):
            z=size(f,b2);assert max(z)==nmax[f],(f,z)
        # counting: is there a set B?  5n=3tau+2e+2p+q1, f=p+q1, e<=7f, 3tau+e+p<=n(n-1)/2, sum G <= n^2
        lines=[(c1,c2,min(g+c1*z-c2*b for (z,b),g in G.items())) for c1 in range(0,16) for c2 in range(0,25)]
        INF=10**9;cur={(0,0):0};bad=[];badline=[];margin=INF;cases=0
        for n in range(1,23):
            nx={}
            for (z0,b0),v in cur.items():
                for (z,b),g in G.items():
                    if z0+z<=4:
                        k=(z0+z,b0+b)
                        if nx.get(k,INF)>v+g:nx[k]=v+g
            cur=nx
            for f in range(1,5):
                if n>nmax[f]:continue
                for q1 in range(f+1):
                    p=f-q1
                    for e in range(7*f+1):
                        t=5*n-2*e-2*p-q1
                        if t<0 or t%3 or t+e+p>n*(n-1)//2:continue
                        cases+=1;v=cur.get((q1,t),INF);margin=min(margin,v-n*n)
                        if v<=n*n:bad.append((n,f,q1,e))
                        if max(c0*n-c1*q1+c2*t for c1,c2,c0 in lines)<=n*n:badline.append((n,f,q1,e))
        print(f"{ln}\n   b(2)={b2}, loss {91-b2}, methods agree: {same}; G(0,beta), beta=0..5: {[G[0,b] for b in range(6)]}, G(1,0)={G[1,0]}; {cases} cases, least sum G - n^2 = {margin}, not contradicted: {len(bad)} (exact), {len(badline)} (linear bounds)",flush=True)
