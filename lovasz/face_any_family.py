"""Affine groups with [bc]^p, [ac]^q translations and rho^p tau rho^p = tau^(q+1). usage: fam.py index n [outfile]
Elements act on row vectors on the right: v -> s*vP + u, u in Q^r modulo the all-ones vector and nZ^r."""
import sys
from fractions import Fraction as Q
L=open('face_any_family.txt').read().split('\n'); idx=int(sys.argv[1]); n=int(sys.argv[2])
p,q,oQ,r,h=map(int,L[4*idx].split()); P=[[int(x)-1 for x in L[4*idx+i].split()] for i in(1,2,3)]; h-=1
# symbolic: element=(perm,sign,vector of linear forms in unknowns)
N=2*r+1
def lin(i): v=[0]*N; v[i]=1; return v
def mul(g,k):   # g then k
    P1,s1,u=g; P2,s2,w=k; new=[None]*r
    for i in range(r): new[P2[i]]=[s2*x for x in u[i]]
    return ([P2[P1[i]] for i in range(r)],s1*s2,[[x+y for x,y in zip(new[i],w[i])] for i in range(r)])
one=(list(range(r)),1,[[0]*N for _ in range(r)])
def pw(g,k):
    x=one
    for _ in range(k): x=mul(x,g)
    return x
rho=(P[0],1,[lin(i) for i in range(r)]); tau=(P[1],1,[lin(r+i) for i in range(r)]); c=(P[2],-1,[[0]*N for _ in range(r)])
ri=mul(mul(c,rho),c); ti=mul(mul(c,tau),c)
X=(list(range(r)),1,[[0]*(N-1)+[1 if i==h else 0] for i in range(r)])
rows=[]
def eq(g,k):
    assert g[0]==k[0] and g[1]==k[1]
    d=[[x-y for x,y in zip(A,B)] for A,B in zip(g[2],k[2])]
    for i in range(r-1): rows.append([x-y for x,y in zip(d[i],d[r-1])])
eq(mul(ri,rho),one); eq(mul(ti,tau),one); eq(pw(mul(tau,ri),3),one); eq(pw(rho,p),X)
eq(mul(mul(X,tau),X),pw(tau,q+1))
def solve(M):   # rows [coefficients | constant], sum + constant = 0; free variables 0
    M=[[Q(x) for x in R] for R in M]; piv=[]; k=0
    for col in range(N-1):
        t=next((i for i in range(k,len(M)) if M[i][col]),None)
        if t is None: continue
        M[k],M[t]=M[t],M[k]; f=M[k][col]; M[k]=[x/f for x in M[k]]
        for i in range(len(M)):
            if i!=k and M[i][col]: f=M[i][col]; M[i]=[x-f*y for x,y in zip(M[i],M[k])]
        piv.append(col); k+=1
    if any(R[-1] for R in M[k:]): print('no affine solution',L[4*idx]); sys.exit()
    v=[Q(0)]*(N-1)
    for i,col in enumerate(piv): v[col]=-M[i][-1]
    return v
val=solve(rows)
def mod(u): return tuple((x-u[-1])%n for x in u)
def ev(g): return (tuple(g[0]),g[1],mod([sum(Q(a)*b for a,b in zip(row,val+[Q(1)])) for row in g[2]]))
def ml(g,k):
    P1,s1,u=g;P2,s2,w=k;new=[0]*r
    for i in range(r): new[P2[i]]=s2*u[i]
    return (tuple(P2[i] for i in P1),s1*s2,mod([x+y for x,y in zip(new,w)]))
rho,tau,c,e=map(ev,(rho,tau,c,one)); a=ml(tau,c); b=ml(rho,c)
def order(g):
    k,x=1,g
    while x!=e: x=ml(x,g);k+=1
    return k
m,l=order(rho),order(tau)
assert [order(x) for x in(a,b,c,ml(a,b))]==[2,2,2,3]
D=[];x=e
for i in range(m): D+=[x,ml(x,c)]; x=ml(x,rho)
can=lambda g:min(ml(d,g) for d in D)
nb={can(ml(a,d)) for d in D}; S=set();x=e
for i in range(l): S.add(can(x)); x=ml(x,tau)
d=len(nb); J=len(nb&S)
print('p,q',p,q,'|Q|',oQ,'rank',r-1,'n',n,'m',m,'l',l,'d',d,'|S|',len(S),'nbrs in S',J,'(Q2) fails' if 5*J>d else '(Q2) ok','|S|<=d/2',2*len(S)<=d,flush=True)
if len(sys.argv)>3:
    ix={can(e):0}; pts=[can(e)]; perm=[[],[],[]]; 
    for g in pts:
        for j,s in enumerate((a,b,c)):
            k=can(ml(g,s))
            if k not in ix: ix[k]=len(pts); pts.append(k)
            perm[j].append(ix[k])
        if len(pts)>3000: print('too many points'); sys.exit()
    open(sys.argv[3],'w').write('%d\n'%len(pts)+'\n'.join(' '.join(map(str,x)) for x in perm)+'\n'); print('v',len(pts))
