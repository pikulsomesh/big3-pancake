# step3.py l m : the numbers of section 6 of ORDER57.md. Reads in/lm/sets.in (maximal sets of 3- and 4-letter relations that may hold together).
# A: coincidences among the points at distance <=2, by matrices modulo a prime (can only find too many). B: by rewriting words (can only find too few). The two must agree.
import itertools,sys
l,m=int(sys.argv[1]),int(sys.argv[2]);K=sys.argv[1]+sys.argv[2]
D=[('bc'*k+b) for k in range(m) for b in('','b')]
def dn(w):
    r,s=0,0
    for ch in w:
        s^=1
        if ch=='c':r=(r+(1 if s==0 else -1))%m
    return r,s
name={dn(d):d for d in D};assert len(name)==2*m and dn('bc'*m)==dn('')==dn('cc')
MEM={}
def dm(x,y):
    if (x,y) not in MEM:MEM[x,y]=name[dn(x+y)]
    return MEM[x,y]
di=lambda x:name[dn(x[::-1])]
# matrices mod a prime p = 1 mod 35 (then 2cos(pi/5), 2cos(pi/7) exist mod p)
def isp(n):
    d,s=n-1,0
    while d%2==0:d//=2;s+=1
    for a in(2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
p=90*10**16+1
while not isp(p):p+=90
def tc(n):                       # w+1/w for w of order 2n: 2cos(pi/n) up to a Galois conjugation
    g=2
    while True:
        w=pow(g,(p-1)//(2*n),p)
        if pow(w,n,p)!=1 and pow(w,2,p)!=1:return (w+pow(w,p-2,p))%p
        g+=1
qm,ql=tc(m),tc(l);q=[[0,1,ql],[1,0,qm],[ql,qm,0]]
def act(w,v):
    v=list(v)
    for ch in reversed(w):
        i='abc'.index(ch);v[i]=(sum(q[i][j]*v[j] for j in range(3) if j!=i)-v[i])%p
    return tuple(v)
iv=pow(4-qm*qm,p-2,p);v0=(1,(2+qm*ql)*iv%p,(2*ql+qm)*iv%p);assert act('b',v0)==v0==act('c',v0)!=act('a',v0)
for r,n in(('ab',3),('bc',m),('ac',l)):assert act(r*n,(3,5,7))==(3,5,7)
paths=['']+[d+'a' for d in D]+[d+'a'+e+'a' for d in D for e in D if e not in('','b')];NP=len(paths);assert NP==4*m*m-2*m+1
img=[act(u,v0) for u in paths];idx={x:i for i,x in enumerate(img)};assert len(idx)==NP
def mat(w):
    c=[act(w,tuple(int(i==j) for i in range(3))) for j in range(3)];return [[c[j][i] for j in range(3)] for i in range(3)]
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(3))%p for j in range(3)] for i in range(3)]
def pairsA(rel):
    P=set();R=mat(rel)
    for u in paths:
        for d in D:
            w=u+d;W1=mat(w);W2=mat(w[::-1]);C=mm(mm(W1,R),W2)       # w r w^-1 ; the inverse gives the same pairs
            for i,x in enumerate(img):
                j=idx.get(tuple(sum(C[a][b]*x[b] for b in range(3))%p for a in range(3)))
                if j is not None and j!=i:P.add((min(i,j),max(i,j)))
    return P
def parts(w):
    s=w.split('a');s[0]=s[-1]+s[0];s=s[:-1];return s[1:]+s[:1]
def reduce(y):                   # cyclic reduction: a.a=1, aba=bab, and for l=5 acaca=cacac
    y=[name[dn(x)] for x in y];ch=True
    while ch and len(y)>1:
        ch=False;k=len(y)
        for i in range(k):
            y=y[1:]+y[:1]
            if y[0]=='':
                if k==2:return ()
                y=[dm(y[-1],y[1])]+y[2:-1];ch=True;break
            if y[0]=='b' and k>2:y=y[1:];y[0]=dm('b',y[0]);y[-1]=dm(y[-1],'b');ch=True;break
            if l==5 and k>3 and y[0]=='c' and y[1]=='c':y=['c',dm('c',y[2])]+y[3:];y[-1]=dm(y[-1],'c');ch=True;break
    return tuple(y)
def canon(y):
    y=tuple(y);z=tuple(di(x) for x in y[::-1]);return min([y[i:]+y[:i] for i in range(len(y))]+[z[i:]+z[:i] for i in range(len(y))])
def pairsB_all():
    R={}
    for i,j in itertools.combinations(range(NP),2):
        for d in D:
            w=paths[i][::-1]+paths[j]+d
            if len(w)%2:continue
            c=reduce(parts(w))
            if len(c)>=3:R.setdefault(canon(c),set()).add((i,j))
    return R
def classes(P):
    f=list(range(NP))
    def g(x):
        while f[x]!=x:x=f[x]
        return x
    for i,j in P:f[g(i)]=g(j)
    return [g(i) for i in range(NP)]
mate={d:dm(d,'b') for d in D};half=[d for d in D if D.index(d)<D.index(mate[d])];assert len(half)==m
nr={d:1+i for i,d in enumerate(D)};two={d:[paths.index(d+'a'+e+'a') for e in D if e not in('','b')] for d in D}
def table(cl):
    G={};near={cl[nr[d]] for d in D};pos={d:i for i,d in enumerate(D)};hp=[(1<<pos[h],1<<pos[mate[h]]) for h in half];c2=[[cl[t] for t in two[d]] for d in D];c1=[cl[nr[d]] for d in D]
    for S in range(1<<2*m):
        k=[(S&x>0)+(S&y>0) for x,y in hp];z=k.count(0)
        if z>=m:G[z,0]=min(G.get((z,0),10**9),1);continue
        if z>m-1:continue
        b=k.count(2);A=[i for i in range(2*m) if S>>i&1];d=len(A);mult={}
        for x in A:
            for t in c2[x]:mult[t]=mult.get(t,0)+1
        inA={c1[x] for x in A};loss=0
        for t,c in mult.items():
            if t==cl[0] or t in inA:loss+=c
            elif t in near:continue
            else:loss+=c-1
        v=1+d+d*d-sum(c*c for c in k)-loss
        if v<G.get((z,b),10**9):G[z,b]=v
    return G
def size(f,b2,upto=300):        # all n <= upto with m N^2 <= 4(2m-2) f sum_j (N-b_j)+
    L=[]
    for n in range(1,upto+1):
        N=2*n;s=0
        for j in range(4000):
            b=(1,2*m+1,b2)[j] if j<3 else max(b2,b2*((j+1)//5+1) if j>=5 else b2)
            if j>5 and b>=N:break
            s+=max(0,N-b)
        if m*N*N<=4*(2*m-2)*f*s:L.append(n)
    return L
if __name__=='__main__':
    B=pairsB_all();can=lambda r:canon(reduce(parts(r)));memo={}
    T={k:{canon(reduce(parts(x.split()[0]))) for x in open(f'in/{K}/T{k}.words')} for k in(3,4)}
    print(f'l={l} m={m}: classes of closed words with 3, 4 letters a from the pairs of points at distance <=2:',[sum(len(c)==k for c in B) for k in(3,4)],'; the same as the lists T3, T4:',[T[k]=={c for c in B if len(c)==k} for k in(3,4)],flush=True)
    for ln in open(f'in/{K}/sets.in'):
        ln=ln.strip();S=[] if ln=='none' else ln.split(' & ')
        for r in S:
            if r not in memo:memo[r]=(pairsA(r),B.get(can(r),set()))
        cA,cB=(classes(set().union(*[memo[r][i] for r in S])) for i in(0,1))
        same=len(set(zip(cA,cB)))==len(set(cA))==len(set(cB))
        G=table(cA);b2=len(set(cA));assert len({cA[nr[d]] for d in D})==2*m
        nmax={}
        for f in range(1,m):z=size(f,b2);nmax[f]=max(z)
        INF=10**9;cur={(0,0):0};bad=[];margin=INF;cases=0
        for n in range(1,max(nmax.values())+1):
            nx={}
            for (z0,b0),v in cur.items():
                for (z,b),g in G.items():
                    if z0+z<m:
                        k=(z0+z,b0+b)
                        if nx.get(k,INF)>v+g:nx[k]=v+g
            cur=nx
            for f in range(1,m):
                if n>nmax[f]:continue
                for q1 in range(f+1):
                    pp=f-q1
                    for e in range((2*m-3)*f+1):
                        t=m*n-2*e-2*pp-q1
                        if t<0 or t%3 or t+e+pp>n*(n-1)//2:continue
                        cases+=1;v=cur.get((q1,t),INF);margin=min(margin,v-n*n)
                        if v<=n*n:bad.append((n,f,q1,e))
        print(f"{ln}\n   b(2)={b2}, methods agree: {same}; largest n for f=1..{m-1}: {list(nmax.values())}; G(0,beta): {[G[0,b] for b in range(m+1)]}, G(1,0)={G[1,0]}; {cases} cases, least sum G - n^2 = {margin}, not contradicted: {len(bad)} {bad[:3]}",flush=True)
