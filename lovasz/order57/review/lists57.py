# Independent check of ORDER57.md: own lists, own P, own relators. import with K='57' or '75' (first digit |ac|, second |bc|)
import itertools,functools,sys
K=sys.argv[1];l,m=int(K[0]),int(K[1]);DIR='../'  # run from the folder review
def prime(n):
    return n>3 and n%2 and all(pow(a,n-1,n)==1 for a in(2,3,5,7,11,13)) and all(n%q for q in range(3,2000,2))
def primes():
    n=140*(10**15+7)+1
    while 1:
        if prime(n):yield n
        n+=140
pg=primes();PR=[next(pg),next(pg)]
def cos2(n,p):   # 2cos(pi/n) mod p
    for g in range(2,99):
        w=pow(g,(p-1)//(2*n),p)
        if pow(w,n,p)==p-1 and all(pow(w,d,p)!=p-1 for d in range(1,n)): return (w+pow(w,-1,p))%p
C=[(cos2(l,p),cos2(m,p)) for p in PR]
def gen(i,k):
    p=PR[k];q=[[0,1,C[k][0]],[1,0,C[k][1]],[C[k][0],C[k][1],0]]
    M=[[int(r==c) for c in range(3)] for r in range(3)];M[i]=[(p-1 if c==i else q[i][c]) for c in range(3)];return M
def mm(A,B,p):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))%p for j in range(3)) for i in range(3))
S={x:[gen(i,0),gen(i,1)] for i,x in enumerate('abc')};I3=tuple(tuple(int(r==c) for c in range(3)) for r in range(3));E=(I3,I3)
@functools.lru_cache(None)
def el(w):
    if not w:return E
    x=el(w[:-1]);return tuple(mm(x[k],S[w[-1]][k],PR[k]) for k in(0,1))
assert el('ab'*3)==E==el('ac'*l)==el('bc'*m) and all(el('ac'*i)!=E for i in range(1,l)) and all(el('bc'*i)!=E for i in range(1,m))
def dih(x,y,n):return [(x+y)[:0]+(x+y)*i+z for i in range(n) for z in('',x)]
D=[('bc'*i+z) for i in range(m) for z in('','b')];AB=dih('a','b',3);AC=dih('a','c',l)
nm={el(d):d for d in D};assert len(nm)==2*m
dm=lambda *x:nm[el(''.join(x))]
di=lambda x:nm[el(x[::-1])]
MU={(x,y):dm(x,y) for x in D for y in D};IV={x:di(x) for x in D}
def canon(y):
    y=tuple(y);z=tuple(IV[x] for x in y[::-1]);n=len(y);return min(min(y[i:]+y[:i],z[i:]+z[:i]) for i in range(n))
def ypart(w):
    k=w.index('a');w=w[k:]+w[:k];return tuple(dm(x) for x in w.split('a')[1:])
word=lambda y:''.join('a'+x for x in y)
ex=[d for d in D if d not in('','b')]
T={r:sorted({canon(y) for y in itertools.product(ex,repeat=r) if len(word(y))%2==0}) for r in(2,3,4)}
rel=lambda p:['c'+p+'c'+p,'aba'+p+'aba'+p]
inv=lambda w:w[::-1]
com=lambda x,y:x+y+inv(x)+inv(y)
sw=lambda s:s.translate(str.maketrans('ab','ba'))
def rels(P):return sum((rel(p) for p in P),[])+[com(x,y) for x,y in itertools.combinations(P,2)]
def getP():
    tau={el('abac'*n if n>=0 else 'caba'*-n):n for n in range(-40,41)};P={}
    for al in('','a'):
        for be in('','a'):
            for y in D:
                for typ,H in(('eq',['','a']),('T',AB),('L',AC)):
                    for h in H:
                        A=el(al+y+h)
                        for z in D:
                            if (len(al+y+h+z+be))%2:continue
                            e=el(z+be);x=tuple(mm(A[k],e[k],PR[k]) for k in(0,1))
                            if x in tau:continue
                            P.setdefault(x,(al+y+h+z+be,set()))[1].add((typ,'xy'[al=='a']+'xy'[be=='a']))
    return tau,P
def conj(x,w):
    A,B=el(w),el(inv(w));return tuple(mm(mm(A[k],x[k],PR[k]),B[k],PR[k]) for k in(0,1))
def orbits(P):
    seen={};orb=[]
    for x0 in P:
        if x0 in seen:continue
        o={x0:{1}};st=[(x0,el(inv(P[x0][0])),1)];
        while st:
            x,xi,s=st.pop()
            for y,yi,t in((xi,x,-s),(conj(x,'c'),conj(xi,'c'),-s),(conj(x,'aba'),conj(xi,'aba'),-s)):
                if y not in P:continue
                if t not in o.setdefault(y,set()):o[y].add(t);st.append((y,yi,t))
        for y in o:seen[y]=len(orb)
        orb.append(o)
    return seen,orb
