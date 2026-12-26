# Exact checks for WIDER.md. python3 check_wider.py [turns.txt]
import sys
from math import gcd
from itertools import product
def mul(A,B,q=0):
    n=len(A);R=[[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return tuple(tuple(x%q if q else x for x in r) for r in R)
def mod(A,q):return tuple(tuple(x%q for x in r) for r in A)
def word(ms,q=0):
    R=ms[0]
    for M in ms[1:]:R=mul(R,M,q)
    return R
def one(n):return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
two=(((0,1),(1,0)),((1,-1),(0,-1)),((1,2),(0,-1)))
three=(((-1,1,1),(0,1,0),(0,0,1)),((1,0,0),(1,-1,2),(0,0,1)),((1,0,0),(0,1,0),(4,2,-1)))
for g in(two,three):
    a,b,c=g;n=len(a);I=one(n)
    assert mul(a,a)==mul(b,b)==mul(c,c)==I and word([a,b]*3)==I
    C=mul(a,c);Ci=mul(c,a);w=mul(a,b);wi=mul(b,a);t=mul(w,Ci);ti=mul(C,wi)
    L={'a':a,'b':b,'c':c};U=[word([M for x in u for M in(a,L[x])]) for u in('bccccc','bcbccc','bccbcc','bcccbc')]
    Ui=[word([M for x in reversed(u) for M in(L[x],a)]) for u in('bccccc','bcbccc','bccbcc','bcccbc')]
    s=[word([w]*i+[t]+[wi]*i) if i else t for i in range(3)];si=[word([w]*i+[ti]+[wi]*i) if i else ti for i in range(3)]
    for i in(1,2,3):assert mul(Ui[0],U[i])==word([Ci]*(5-i)+[t]+[C]*(5-i))
    assert word([C,t,Ci])==word([ti,s[1],t])                               # section 3: conjugates of t by C
    assert word([C,C,t,Ci,Ci])==word([word([ti,si[1],t]),word([ti,s[2],t]),word([ti,s[1],t])])
    # (H) and the orders, by listing D mod q
    bad=[]
    for q in range(4,130 if n==2 else 100):
        A,Bq,Cq=(mod(M,q) for M in g)
        if len({A,Bq,Cq,mod(I,q)})<4:continue
        u=mul(Bq,Cq,q);x=mod(I,q);D=set();m=0
        while 1:
            D|={x,mul(x,Bq,q)};m+=1;x=mul(x,u,q)
            if x==mod(I,q):break
        ov=len(D&{word([A,y,A],q) for y in D})
        if n==2:assert m==q//gcd(q,3) and ov==1
        else:
            if gcd(q,30)==1:assert m==q and ov==1
            elif ov>1:bad.append((q,ov))
    print(n,'x',n,'family: relations, block identities, |bc| and D n aDa = 1 confirmed; other overlaps',bad)
# the 9 conjugates' span in the 3x3 family, over a prime field (rank 8 mod P gives rank 8 over Q)
P=1000003;a,b,c=three;u=mul(b,c);n1=[[u[i][j]-(i==j) for j in range(3)] for i in range(3)];n2=mul(n1,n1);h=pow(2,-1,P)
assert mul(n2,n1)==((0,)*3,)*3
X=[[(n1[i][j]-h*n2[i][j])%P for j in range(3)] for i in range(3)];rows=[]
for L_ in range(5):
    for s in product((a,b,c),repeat=L_):
        g=word([one(3)]+list(s),P);gi=word([one(3)]+list(reversed(s)),P);rows.append([v for r in word([g,X,gi],P) for v in r])
rk=0
for col in range(9):
    pv=next((i for i in range(rk,len(rows)) if rows[i][col]),None)
    if pv is None:continue
    rows[rk],rows[pv]=rows[pv],rows[rk];iv=pow(rows[rk][col],-1,P)
    for i in range(rk+1,len(rows)):
        f=rows[i][col]*iv%P
        if f:rows[i]=[(x-f*y)%P for x,y in zip(rows[i],rows[rk])]
    rk+=1
print('span of the conjugates of log(bc) has dimension',rk);assert rk==8
if len(sys.argv)>1:   # every line is a word meeting all conditions of Theorem C
    ok=[];miss=[]
    for line in open(sys.argv[1]):
        q,W=line.split();q=int(q)
        if W=='-':miss.append(q);continue
        m=q//gcd(q,3);x=(1,0,0,1);P=set()
        for ch in W:
            t=-1 if ch=='b' else 2;x=(x[1],(t*x[1]-x[0])%q,x[3],(t*x[3]-x[2])%q);P.add((x[0],x[2]))
        assert x==(1,0,0,1) and len(P)==len(W) and len(W)%2==0 and 2*len(W)<=m and m>=18;ok.append(q)
    print('words verified for',len(ok),'moduli from',min(ok),'to',max(ok),'none found for',miss)
    print('moduli of the range without a line',[q for q in range(min(ok),max(ok)) if q not in set(ok)|set(miss)])
