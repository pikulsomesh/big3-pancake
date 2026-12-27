# Independent floating-point check: each block value as a linear program (scipy), random parameters.  python3 check_face_all_lp.py count seed [1 = with one block of kind I]
import sys,random
from scipy.optimize import linprog
R=random.Random(int(sys.argv[2]));R1=len(sys.argv)>3;cnt={};worst={}
def phi(d):
    k0=-(-d//3);return min([i*(d-i+1) for i in range(k0,2*k0-1)]+[d*k0]),k0
def Psi(i,j,d,ph,k0):           # least number of edges between i points and the other j points
    v=0
    if i<=d:v=max(v,i*(d+1-i))
    if j<=d:v=max(v,j*(d+1-j))
    if min(i,j)>=k0:v=max(v,ph)
    return v
def share(n,om,k):
    return min((n*(k-2)-om*min(k*(k-1)/2,(n*k-t)/2))/t for t in [n*k*i/400 for i in range(1,401)]+[x for x in [n*k-k*(k-1)] if x>0])
for it in range(int(sys.argv[1])):
    while True:
        d=R.randint(12,39);n=d/2;l=R.choice(range(4,int(n)+1,2));pm=l*(l-1)/2
        if pm>=2*n:break
    p=R.choice([pm,2*n,R.uniform(2*n,pm),min(pm,max(2*n,n*(2*l)**.5))]);th=2*n/p;om=2-th;ph,k0=phi(d)
    if R1:                               # one block of kind I with b0 singles, a other points outside S
        b0=3
        while b0*(2*n+1-b0-l)>=2*n:b0+=2
        a=R.randint(1,int(2*n)+3);F=max(min(a,b0,2*n-l),a*(2*n+1-a-l)/2)
        F=R.choice([F,R.uniform(F,max(F,n))]);PR=min(a*l/2,(n*l-ph/2+F)/2,pm)
        if PR<n+F:continue
        PR=R.choice([PR,R.uniform(n+F,PR)]);th=(n+F)/PR;om=2-th;p=R.choice([PR,pm,R.uniform(PR,pm)])
    typ=R.choice(['0','P','L','PP','PL']);j=dict(zip(['0','P','L','PP','PL'],[0,1,1,2,2]))[typ]
    k=R.choice([3,3,3,4,5,R.randint(3,int(3*n))]) if 'L' in typ else 0
    h={'0':0,'P':2,'L':k,'PP':4,'PL':2+k}[typ]
    b=R.randint(2,int(3*n))
    if b+j<3 or (j==2 and b%2):continue
    c=R.choice([h+R.randint(0,k0+2),h+R.randint(0,3),10**6])
    c=max(c,b0-1) if R1 else c;N=b+j;cQ=N-2 if N%2==0 else N-1
    s=max(0,share(n,om,k)) if k else 0;bur=om*typ.count('P');M=2*n*l-l*(l-1)
    # x3,xa,xb,x1,C,z,bl,y ; xa: w,w',Y1  xb: w,w',Y2 (for typ L the part Y is Y2)
    A=[];r=[]
    def le(a,v):A.append(a);r.append(v)
    sh=[0,0,s,s] if k else [0]*4;T=[3,2,2,1]
    le([-om*T[i]+sh[i] for i in range(4)]+[0,0,0,-1],-(n*cQ-bur))
    le(sh+[1,0,th,-1],-(n*(cQ-b)-bur))
    if j==0:le([0,1,1,1,0,0,0,0],0)
    if typ=='P':le([0,0,1,1,0,0,0,0],0)
    if typ=='L':le([0,1,0,1,0,0,0,0],0)
    if 'P' in typ:le([0,2,0,1,0,0,0,0],2*b)
    if typ=='PP':le([0,0,2,1,0,0,0,0],2*b)
    if k:le([0,0,2,1,0,0,0,0],k*b);le([0,0,1,1,0,0,0,0],n*k)
    le([3,1,1,0,0,0,0,0],b*(b-1)/2)
    le([0,0,0,0,-1,1,0,0],0);le([0,0,0,0,0,1,2,0],b*l);le([0,0,0,0,0,0,1,0],p)
    P=lambda i,jj:Psi(i,jj,d,ph,k0)
    le([3,1,1,0,0,0,0,0],n*b-P(b,l+c)/2)
    le([3,1,1,0,0,1,2,0],n*(l+b)-P(l+b,c)/2-p)
    if h:
        le([3,3,3,(3 if j==2 else 1),0,0,0,0],n*(b+h)-P(b+h,l+c-h)/2)
        le([3,3,3,(3 if j==2 else 1),0,1,2,0],n*(l+b+h)-P(l+b+h,c-h)/2-p)
    if j==2:
        le([3,3,1,1,0,0,0,0],n*(b+2)-P(b+2,l+c-2)/2)
        le([3,3,1,1,0,1,2,0],n*(l+b+2)-P(l+b+2,c-2)/2-p)
    if c<=2*n:
        D=2*n+1-l-c
        le([0,0,0,0,-1,0,0,0],-(c-h)*D/2);le([0,-1,-1,-1,-1,0,0,0],-c*D/2);le([0,0,0,0,0,-1,-2,0],-(M-c*l))
    q=linprog([0]*7+[1],A_ub=A,b_ub=r,A_eq=[[3,2,2,1,1,0,1,0]],b_eq=[n*b],bounds=[(0,None)]*7+[(None,None)],method='highs')
    if q.status==2:cnt[typ,'infeasible']=cnt.get((typ,'infeasible'),0)+1;continue
    assert q.status==0,q
    cnt[typ,'ok' if q.fun>1e-7 else 'BAD']=cnt.get((typ,'ok' if q.fun>1e-7 else 'BAD'),0)+1
    if q.fun<worst.get(typ,(9e9,))[0]:worst[typ]=(round(q.fun,4),d,l,round(p,2),b,k,c)
    if q.fun<=1e-7:print('BAD',typ,q.fun,d,l,p,b,k,c)
print(cnt);print(worst)
