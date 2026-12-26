# Usage: python3 constants.py            (table of K for m = 5 to 12)
#        python3 constants.py density    (least density of A for m = 5, 6, 7)
# Finite case check of the sharper table (section "Small m") in exact arithmetic.
# For m, n: K = sup e(A)/|A| and rho = inf i(A)/(|A|-1) over all blocks allowed by the table.
from fractions import Fraction as F
import sys
def ceilm(x): # largest integer < x
    return -((-x.numerator)//x.denominator)-1
def run(m,n,kmax=None):
    a=n//2; c=F(a,m-n+a); u=(1+c)/m
    if 3*u>=1 or 1-(1+c)*min(F(3,2),F(3,m))<0 or c>=1: return None
    # largest s (steps 1/80) with (1-s)k-2 >= (1-2s+c)q for all k>=4
    def ok(s):
        for k in range(4,200):
            q=min(F(k,2),F(k*(k-1),2*m))
            if (1-s)*k-2<(1-2*s+c)*q: return False
        return (1-c)/2*200-2>0 and 1-2*s+c>=0
    S=[F(i,80) for i in range(0,41) if ok(F(i,80))]
    if not S: return None
    s=max(S); 
    if s<=0: return None
    res=[]
    def add(ty,k,U,L,x=0,Y=0,tot=0):
        # U = bound for e(Z) without the edges to the small part Y, x = edges Z-Y, tot = edges leaving Y
        if L>U+x: return
        e1=F(U+x); c1=(F(e1,k),k,e1)
        r1=F(2*m*k-e1,2*(k-1))
        if Y:
            e2=U+tot-x; r2=F(2*m*(k+Y)-e2,2*(k+Y-1)); res.append((min(F(e1,k),F(e2,k+Y)),max(r1,r2),ty,k,x,((k,e1),(k+Y,e2))))
        else: res.append((F(e1,k),r1,ty,k,x,((k,F(e1)),)))
    kmax=kmax or 12*m
    for k in range(2,kmax+1):
        L=max(0,k*(2*m+1-k)); Lc=max(0,2*k*(m-(k-1)//2))
        if k>=3 and k%2: add('i,Y0 in Q',k,n*k+2*m-1,L)
        if k>=3 and k%2: add('i,Y0 not in Q',k,n*k+2*m-1,Lc)
        if k>=4 and k%2==0: add('ii',k,n*k+4*m-1,Lc)
        if k>=3 and k%2:
            for p in range(0,k*(k-1)//2+1):
                g=ceilm(2*m-2*s*p)      # E+2mC' < 2m-2sp
                if g<0: break
                add('iii',k,n*k+g+2*p,L)
            for x in range(0,min(3*k,6*m)+1): add('iv,|Y|=3',k,n*k+2*m-1,L,x,3,6*m)
            for x in range(0,min(2*k,4*m-2)+1): add('iv,pair',k,n*k+ceilm(2*m*(1+u)),L,x,2,4*m-2)
        if k%2==0:
            for x in range(0,min(2*k,4*m-2)+1): add('v',k,n*k+ceilm(2*m*u),L,x,2,4*m-2)
            for x in range(0,min(4*k,8*m-4)+1): add('vi,2 pairs',k,n*k+ceilm(4*m*u),L,x,4,8*m-4)
            for x in range(0,min(5*k,10*m-2)+1): add('vi,pair+3',k,n*k+ceilm(2*m*u),L,x,5,10*m-2)
            for p in range(0,100):
                g=ceilm(2*m*u-2*s*p)
                if g<0: break
                for x in range(0,min(2*k,4*m-2)+1): add('vi,pair+large',k,n*k+g+2*p,L,x,2,4*m-2)
    K=max(res); r=min(res,key=lambda t:t[1]); small=min(t[3] for t in res)
    return c,s,K,r,small,res
def density(m,n):
    # least i(A)/(|A|-1) when e(A) is rounded down to an even number (e(A) = 2m|A| - 2i(A))
    best=None
    for t in run(m,n)[5]:
        for_a=[]
        for (size,e) in t[5]:
            i=-((-(2*m*size-ifl(e)))//2); for_a.append(F(i,size-1))
        r=max(for_a); best=min(best,(r,t[2],t[3])) if best else (r,t[2],t[3])
    return best
def ifl(x): return x.numerator//x.denominator
if __name__=="__main__":
    if len(sys.argv)>1:   # python3 constants.py density
        for m in (5,6,7):
            for n in (2,3): b=density(m,n); print("density",m,n,b[0],float(b[0]),b[1:])
        print("planar bounds 3l/(2l-3):",{l:round(3*l/(2*l-3),3) for l in (4,5,6,7)}); sys.exit()
    for m in range(5,13):
        for n in range(2,max(3,m//3)+1):
            z=run(m,n)
            if not z: print(m,n,'accounting fails');continue
            c,s,K,r,sm,res=z
            by={}
            for t in res: by[t[2]]=max(by.get(t[2],0),t[0])
            print(f"m={m} n={n} c={c} s={s} K={float(K[0]):.3f} (n+{float(K[0]-n):.3f}) at {K[2]} k={K[3]} | rho={float(r[1]):.3f} at {r[2]} k={r[3]} | min k {sm}",{a:round(float(b),2) for a,b in by.items()} if m<8 else '')
