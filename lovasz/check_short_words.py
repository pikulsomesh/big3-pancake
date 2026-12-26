# Random meet-in-the-middle: shortest-found even word without bb, distinct points, length <= m/2, for primes in the class of Theorem E
import sys,random,math
def go(p):
    random.seed(p);h=pow(2,-1,p)
    def nz(M):
        i=next(x for x in M if x);t=pow(i,-1,p);return tuple(x*t%p for x in M)
    def raw(A,B):
        a,b,c,d=A;e,f,g,k=B;return ((a*e+b*g)%p,(a*f+b*k)%p,(c*e+d*g)%p,(c*f+d*k)%p)
    a=(1,3*h%p,2,p-1);b=(1,0,0,p-1);c=(5,(-12)%p,2,p-5);gen={'b':raw(a,b),'c':raw(a,c)}
    N=raw(b,c)                      # bc; its axis pair is {+-sqrt 6}; point gD is identified by exact coset below
    bc=N;m=1;y=nz(bc)
    while y!=(1,0,0,1):y=nz(raw(y,bc));m+=1
    D=[];y=(1,0,0,1)
    for _ in range(m):D+= [y,raw(y,b)];y=raw(y,bc)
    Ds={nz(d) for d in D};inv=lambda M:(M[3],-M[1]%p,-M[2]%p,M[0])
    n=int(3*p**1.5)
    for L in range(6,m//4+1):
        tab={}
        for side in (0,1):
            for _ in range(min(n,int(4*1.7**L))):
                w=''.join('b' if random.random()<.45 else 'c' for _ in range(L)).replace('bb','bc')
                y=(1,0,0,1)
                for x in w:y=raw(y,gen[x])
                if side==0:tab[nz(y)]=w;continue
                u=tab.get(nz(inv(y)))
                if u is None:continue
                W=u+w
                if 'bb' in W+W[0]:continue
                g=[(1,0,0,1)]
                for x in W:g.append(raw(g[-1],gen[x]))
                assert nz(g[-1])==(1,0,0,1);g=g[1:]
                if all(nz(raw(inv(g[i]),g[j])) not in Ds for i in range(len(g)) for j in range(i)):return m,len(W),W
    return m,None,None
if __name__=='__main__':
    for p in map(int,sys.argv[1:]):
        m,r,W=go(p);print('p',p,'m',m,'m/2',m//2,'r',r,'r/log2(p^3)',r and round(r/math.log2(p**3),2),W,flush=True)
