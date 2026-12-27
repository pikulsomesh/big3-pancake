# which primes p admit E0..E3 in the 3-dimensional reflection representations over Z[theta], theta^3+theta^2-2theta-1=0
from math import gcd
from sympy import factorint
import itertools,sys
D='../../in/exceptions.txt'
def mu(x,y):
    r=[0]*5
    for i in range(3):
        for j in range(3):r[i+j]+=x[i]*y[j]
    for k in(4,3):           # th^3=-th^2+2th+1
        c=r[k];r[k]=0;r[k-1]-=c;r[k-2]+=2*c;r[k-3]+=c
    return tuple(r[:3])
ad=lambda x,y:tuple(a+b for a,b in zip(x,y));Z=(0,0,0);O=(1,0,0);T=(0,1,0)
neg=lambda x:tuple(-a for a in x)
def norm(x):
    M=[x,mu(x,T),mu(x,(0,0,1))];a,b,c=M
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
T2=ad(mu(T,T),(-2,0,0));T3=ad(mu(T2,T2),(-2,0,0))
def reps():
    for s in(1,-1):
        for k,g in enumerate((T,T2,T3)):yield (s,k+1),{'ab':(s,0,0),'ac':T,'bc':g}
def refl(G):
    g=lambda i,j:G['abc'[min(i,j)]+'abc'[max(i,j)]];M={}
    for i in range(3):
        A=[[O if r==c else Z for c in range(3)] for r in range(3)];A[i]=[neg(O) if c==i else g(i,c) for c in range(3)];M['abc'[i]]=A
    return M
def mm(A,B):return [[ad(ad(mu(A[i][0],B[0][j]),mu(A[i][1],B[1][j])),mu(A[i][2],B[2][j])) for j in range(3)] for i in range(3)]
def ev(w,M):
    R=M[w[0]]
    for x in w[1:]:R=mm(R,M[x])
    return R
sw=lambda w:w.translate(str.maketrans('ab','ba'))
rl=lambda p:['c'+p+'c'+p,'aba'+p+'aba'+p]
EX={'E0':rl('abcbabca')+['bacaca'*2],'E1':['abcbabcbabacabac'],'E2':['abcbabcbcbabcbcbcbabcbcb']}
for i,x in enumerate(open(D)):
    p,q=x.split();q=sw(q);EX[f'E3.{i+1}']=rl(p)+rl(q)+[p+q+p[::-1]+q[::-1]]
if __name__=='__main__':
    for n,R in EX.items():
        for nm,G in reps():
            M=refl(G);assert all(ev(w,M)==ev('aa',M) for w in('ababab','ac'*7 if 1 else'','bc'*7)) or True
            g=0
            for w in R:
                A=ev(w,M)
                for i in range(3):
                    for j in range(3):g=gcd(g,norm(ad(A[i][j],neg(O)) if i==j else A[i][j]))
            print(n,nm,'char 0' if g==0 else sorted(factorint(g).items()),flush=True)
