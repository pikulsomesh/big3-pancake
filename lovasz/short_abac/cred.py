import sys
from blk import *
def hull(n,s,p,h):
    k=s+2*p; deg=n*k-2*p
    pts=[(0,0.0)]+[(t,G(n,s,p,t)+h) for t in range(1,deg+1)]
    if (s+p>2 and min(y for x,y in pts)<-1e-9) or G(n,s,p,0)+h<-1e-9: return None
    H=[]
    for q in pts:
        while len(H)>=2 and (H[-1][1]-H[-2][1])*(q[0]-H[-2][0])>=(q[1]-H[-2][1])*(H[-1][0]-H[-2][0])-1e-12: H.pop()
        H.append(q)
    return [((b[1]-a[1])/(b[0]-a[0]), a[1]-(b[1]-a[1])/(b[0]-a[0])*a[0]) for a,b in zip(H,H[1:])]
def blockc(n,s1,s2,O,r1,c,gam,H,ret=False,gs=None):
    """singles weight2 credit gs (default gam); parts O pay n+hull"""
    gs=gam if gs is None else gs
    pR=n-s2-sum(p for s,p in O)
    if pR<0: return None
    cats=[]
    def add(nm,s,p):
        if s+p>0: k=s+2*p; cats.append((nm,k,p,n*k-2*p,(k*k-k)/2-p))
    add('S1',s1,0); add('S2',0,s2)
    for i,(s,p) in enumerate(O): add('Y%d'%i,s,p)
    add('R1',r1,0); add('R2',0,pR)
    tot=sum(x[1] for x in cats)
    if tot<2*n+1 or tot%2==0: return None
    v=tot+1; m=len(cats)
    T=list(itertools.combinations_with_replacement(range(m),3)); nO=len(O)
    Aeq=[];beq=[];A=[];b=[]
    for i,x in enumerate(cats): Aeq.append([t.count(i) for t in T]+[0]*nO); beq.append(x[3])
    for i in range(m):
        for j in range(i,m):
            A.append([t.count(i)*(t.count(i)-1)/2 if i==j else t.count(i)*t.count(j) for t in T]+[0]*nO); b.append(cats[i][4] if i==j else cats[i][1]*cats[j][1])
    for S in range(1,2**m-1):
        if not S&1: continue
        E=[i for i in range(m) if S>>i&1]; k=sum(cats[i][1] for i in E); p=sum(cats[i][2] for i in E)
        cut=max(c(k,v)-p, c(k+1,v)-(n-p))
        A.append([-(0<sum(1 for a in t if a in E)<3) for t in T]+[0]*nO); b.append(-cut)
    yi=[i for i,x in enumerate(cats) if x[0][0]=='Y']; ri=[i for i,x in enumerate(cats) if x[0][0]=='R']
    cost=[0.0]*(len(T)+nO); inB=[not any(a in ri for a in t) and all(t.count(y)<=1 for y in yi) for t in T]
    base=n*nO+gs*s2
    # weight2 single: n-(n-gs)T/(2n-2) = gs+(n-gs)/(2n-2)*(out)
    for ti,t in enumerate(T):
        if not inB[ti]:
            for a in t:
                if cats[a][0]=='S1': cost[ti]+=1
                if cats[a][0]=='S2': cost[ti]+=(n-gs)/(2*n-2)
    for idx,(y,(s,p)) in enumerate(zip(yi,O)):
        cost[len(T)+idx]=1
        for sl,ic in H[(s,p)]:
            A.append([sl*(t.count(y) if inB[ti] else 0) for ti,t in enumerate(T)]+[-(j==idx) for j in range(nO)]); b.append(-ic)
    r=linprog(cost,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*len(T)+[(None,None)]*nO,method='highs')
    if r.status!=0: return None
    if ret: return r.fun+base,{''.join(cats[a][0]+' ' for a in t):round(x,2) for t,x in zip(T,r.x) if x>1e-7}
    return r.fun+base
