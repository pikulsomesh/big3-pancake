from lib import *
import math
def block(n,s1,s2,O,r1,c,f=None,ret=False):
    """least payment of a block: singles s1 (weight1), s2 (weight 2); O list of (s,p); r1 weight-1 outside; f: (type)->list of (slope,icpt) lines, pay>= n+max"""
    pR=n-s2-sum(p for s,p in O)
    if pR<0: return None
    cats=[]; # (name,k,p,deg,inside cap)
    def add(nm,s,p): 
        if s+p>0: k=s+2*p; cats.append((nm,k,p,n*k-2*p,(k*k-k)/2-p))
    add('S1',s1,0); add('S2',0,s2)
    for i,(s,p) in enumerate(O): add('Y%d'%i,s,p)
    add('R1',r1,0); add('R2',0,pR)
    tot=sum(x[1] for x in cats); 
    if tot<2*n+1 : return None
    v=tot+1
    if v%2: return None
    m=len(cats)
    T=list(itertools.combinations_with_replacement(range(m),3))
    nT=len(T); nv=nT+len(O)
    Aeq=[];beq=[];A=[];b=[]
    for i,x in enumerate(cats): Aeq.append([t.count(i) for t in T]+[0]*len(O)); beq.append(x[3])
    for i in range(m):
        for j in range(i,m):
            row=[]
            for t in T:
                ci,cj=t.count(i),t.count(j); row.append(ci*(ci-1)/2 if i==j else ci*cj)
            A.append(row+[0]*len(O)); b.append(cats[i][4] if i==j else cats[i][1]*cats[j][1])
    for S in range(1,2**m-1):
        if not S&1: continue
        E=[i for i in range(m) if S>>i&1]; k=sum(cats[i][1] for i in E); p=sum(cats[i][2] for i in E)
        cut=max(c(k,v)-p, c(k+1,v)-(n-p))
        if cut<=0: continue
        A.append([-(0<sum(1 for a in t if a in E)<3) for t in T]+[0]*len(O)); b.append(-cut)
    yi=[i for i,x in enumerate(cats) if x[0][0]=='Y']; si=[i for i,x in enumerate(cats) if x[0][0]=='S']; ri=[i for i,x in enumerate(cats) if x[0][0]=='R']
    cost=[0]*nv; inB=[]
    for ti,t in enumerate(T):
        B=not any(a in ri for a in t) and all(t.count(y)<=1 for y in yi)
        inB.append(B)
        if not B:
            for a in t:
                if a in si: cost[ti]+=1 if cats[a][0]=='S1' else .5
    base=0
    for idx,(y,(s,p)) in enumerate(zip(yi,O)):
        base+=n
        if s+p==2:
            for ti,t in enumerate(T):
                if t.count(y)==2: cost[ti]-=1
        elif f:
            cost[nT+idx]=1
            for sl,ic in f(s,p):
                A.append([sl*(t.count(y) if inB[ti] else 0) for ti,t in enumerate(T)]+[-(j==idx) for j in range(len(O))]); b.append(-ic)
    r=linprog(cost,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs')
    if r.status!=0: return None if r.status==2 else ('?',r.status)
    if ret: return r.fun+base,{tuple(cats[a][0] for a in t):round(x,2) for t,x in zip(T,r.x) if x>1e-7}
    return r.fun+base
