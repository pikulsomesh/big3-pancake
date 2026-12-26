# a=[[1,3/2],[2,-1]]/2.., b=diag(1,-1), c=[[5,-12],[2,-5]]; projective matrices mod p
import sys
from itertools import product
def isp(n): return n>1 and all(n%i for i in range(2,int(n**.5)+1))
def run(p,find=True):
    h=pow(2,-1,p);chi=lambda x:1 if pow(x%p,(p-1)//2,p)==1 else -1
    def norm(M):
        i=next(x for x in M if x);t=pow(i,-1,p);return tuple(x*t%p for x in M)
    def mul(A,B):
        a,b,c,d=A;e,f,g,k=B;return norm(((a*e+b*g)%p,(a*f+b*k)%p,(c*e+d*g)%p,(c*f+d*k)%p))
    a=norm((1,3*h%p,2,-1%p));b=norm((1,0,0,-1%p));c=norm((5,-12%p,2,-5%p));I=(1,0,0,1)
    def order(x):
        k=1;y=x
        while y!=I:y=mul(y,x);k+=1
        return k
    bc=mul(b,c);m=order(bc);l=order(mul(a,c));assert order(mul(a,b))==3
    D=set();y=I
    for _ in range(m):D.add(y);D.add(mul(y,b));y=mul(y,bc)
    aDa={mul(mul(a,d),a) for d in D};H=len(D&aDa)==1
    cls=p%4==3 and chi(6)==1 and chi(105)==1 and chi(345)==-1
    if cls: assert H and m%2 and l%2,(p,m,l,H)
    r=None;w=None
    if find and H and m>=18:
        # meet in the middle over words with no bb (cyclically), even length <= m/2
        gens={'b':mul(a,b),'c':mul(a,c)}
        inv=lambda M:norm((M[3],-M[1]%p,-M[2]%p,M[0]))
        layer={I:['']};L=0;layers=[layer]
        while r is None and 2*(L+1)<=min(m//2,24):
            nl={}
            for g,ws in layers[-1].items():
                for u in ws:
                    for x in 'bc':
                        if x=='b' and u.endswith('b'):continue
                        nl.setdefault(mul(g,gens[x]),[]).append(u+x)
            layers.append(nl);L+=1
            for g,ws in nl.items():
                q=nl.get(inv(g))
                if not q:continue
                for u,z in product(ws,q):
                    W=u+z
                    if 'bb' in W+W[0]:continue
                    y=I;P=[]
                    for x in W:
                        y=mul(y,gens[x]);P.append(min(mul(y,d) for d in D))
                    if len(set(P))==len(P):r=len(W);w=W;break
                if r:break
    return cls,H,m,l,r,w
if __name__=='__main__':
    lo,hi,only=int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3
    for p in range(lo,hi):
        if not isp(p) or p in(2,3,5,7,23):continue
        chi=lambda x:pow(x%p,(p-1)//2,p)==1
        c0=p%4==3 and chi(6) and chi(105) and not chi(345)
        if only and not c0:continue
        c,H,m,l,r,w=run(p);print(p,'class' if c else '-','H' if H else 'noH','m',m,'l',l,'r',r,w,flush=True)
