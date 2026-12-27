# groups G = <a,b,c>, G+ = SL(2,p), a inverts ab and ac: 4x4 matrices diag(x, x^a), a = block swap. Which exceptions hold?
import sys
from psl import EX,D
sw=lambda w:w.translate(str.maketrans('ab','ba'))
ex=[x.split() for x in open(D)]
def m2(A,B,p):return ((A[0]*B[0]+A[1]*B[2])%p,(A[0]*B[1]+A[1]*B[3])%p,(A[2]*B[0]+A[3]*B[2])%p,(A[2]*B[1]+A[3]*B[3])%p)
inv=lambda A,p:(A[3],-A[1]%p,-A[2]%p,A[0])
def grp(p,y,z):
    X=(0,p-1,1,p-1);Xi=inv(X,p)
    for al in range(p):
        for be in range(p):
            ga=(y+al+be)%p;Z=(al,be,ga,(z-al)%p)
            if (Z[0]*Z[3]-Z[1]*Z[2])%p==1:
                return X,Z
def run(p):
    th=[x for x in range(p) if (x**3+x*x-2*x-1)%p==0]
    for y in th:
        for z in th:
            r=grp(p,y,z)
            if r is None:continue
            X,Z=r;I=(1,0,0,1)
            # element: (sigma, A, B): (diag(A,B)) * a^sigma ; a diag(A,B) a = diag(B,A)
            mul=lambda g,h:(g[0]^h[0],m2(g[1],h[2] if g[0] else h[1],p),m2(g[2],h[1] if g[0] else h[2],p))
            E=(0,I,I);a=(1,I,I);ab=(0,X,inv(X,p));ac=(0,Z,inv(Z,p));G={'a':a,'b':mul(a,ab),'c':mul(a,ac)}
            def ev(w):
                r=E
                for x in w:r=mul(r,G[x])
                return r
            def order(g):
                k=1;x=g
                while x!=E:x=mul(x,g);k+=1
                return k
            assert all(ev(x+x)==E for x in'abc') and order(ev('ab'))==3
            o=(order(ev('ac')),order(ev('bc')))
            if o!=(7,7):continue
            t=ev('abac');T={};x=E;k=order(t)
            for i in range(k):T[x]=i;x=mul(x,t)
            Ds={ev('bc'*i+s) for i in range(7) for s in('','b')};Ds2={ev('ac'*i+s) for i in range(7) for s in('','a')}
            conj=lambda S,g:{mul(mul(G[g],d),G[g]) for d in S}
            ov=len(Ds&conj(Ds,'a'));ov2=len(Ds2&conj(Ds2,'b'))
            hit=[]
            if ev('bacaca'*2)==E or ev('abcbcb'*2)==E:hit.append('E0')
            if ev('abcbabcbabacabac')==E:hit.append('E1')
            if ev(EX['E2'][0])==E or ev(sw(EX['E2'][0]))==E:hit.append('E2')
            for i,(P,q) in enumerate(ex):
                if (ev(P) in T and ev(sw(q)) in T) or (ev(sw(P)) in T and ev(q) in T):hit.append(f'E3.{i+1}')
            if hit:print('p',p,'traces bc,ac',y,z,'k',k,'overlap',ov,ov2,hit,flush=True)
if __name__=='__main__':
    for p in(7,13,29,41,43,71,83,97,113,127,139,167,181):run(p)
