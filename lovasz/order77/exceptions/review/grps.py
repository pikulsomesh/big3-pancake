# tables of test groups. kinds: refl s k p thetaindex | sl p y z | e1
import sys
from psl import reps,refl
def table(gens,mul,E):
    idx={E:0};L=[E];T=[]
    i=0
    while i<len(L):
        r=[]
        for g in gens:
            y=mul(L[i],g)
            if y not in idx:idx[y]=len(L);L.append(y)
            r.append(idx[y])
        T.append(r);i+=1
    return T
def refl_group(nm,p,th):
    M=refl(dict(reps())[nm]);G=[tuple(sum(c*th**k for k,c in enumerate(M[x][i][j]))%p for i in range(3) for j in range(3)) for x in 'abc']
    mul=lambda A,B:tuple((A[3*i]*B[j]+A[3*i+1]*B[3+j]+A[3*i+2]*B[6+j])%p for i in range(3) for j in range(3))
    return table(G,mul,(1,0,0,0,1,0,0,0,1))
def sl_group(p,y,z,quot=False):
    from slreal import grp,m2,inv
    X,Z=grp(p,y,z);I=(1,0,0,1)
    def nrm(A):
        if not quot:return A
        B=tuple(-a%p for a in A);return min(A,B)
    mul=lambda g,h:(g[0]^h[0],nrm(m2(g[1],h[2] if g[0] else h[1],p)),nrm(m2(g[2],h[1] if g[0] else h[2],p)))
    I=nrm(I);a=(1,I,I);G=[a,mul(a,(0,X,inv(X,p))),mul(a,(0,Z,inv(Z,p)))]
    return table(G,mul,(0,I,I))
def write(T,f):open(f,'w').write(f'{len(T)}\n'+''.join('%d %d %d\n'%tuple(r) for r in T))
def swap(T):return [[r[1],r[0],r[2]] for r in T]
roots=lambda p:[x for x in range(p) if (x**3+x*x-2*x-1)%p==0]
