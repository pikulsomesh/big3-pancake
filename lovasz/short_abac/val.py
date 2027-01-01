# random LP vertices: test the inequalities used in seven.cpp
import random,sys
from cred import *
random.seed(5)
def run(n,N):
    c=cfun(n); ok=0; worst=9
    while ok<N:
        nO=random.choice([0,1,2]); O=[(random.randint(0,3),random.randint(0,3)) for _ in range(nO)]
        if any(s+p<2 for s,p in O): continue
        s1=random.randint(0,9); s2=random.randint(0,4); pR=n-s2-sum(p for s,p in O)
        if pR<0 or s1+s2<2: continue
        r1=random.randint(0,9)
        cats=[('S1',s1,0),('S2',2*s2,s2)]+[('Y%d'%i,s+2*p,p) for i,(s,p) in enumerate(O)]+[('R1',r1,0),('R2',2*pR,pR)]
        cats=[x for x in cats if x[1]>0]; tot=sum(x[1] for x in cats)
        if tot<2*n+1 or tot%2==0: continue
        v=tot+1;m=len(cats);T=list(itertools.combinations_with_replacement(range(m),3));A=[];b=[]
        for i in range(m):
            for j in range(i,m):
                A.append([t.count(i)*(t.count(i)-1)/2 if i==j else t.count(i)*t.count(j) for t in T]); b.append((cats[i][1]**2-cats[i][1])/2-cats[i][2] if i==j else cats[i][1]*cats[j][1])
        cu=lambda E:max(c(sum(cats[i][1] for i in E),v)-sum(cats[i][2] for i in E),c(sum(cats[i][1] for i in E)+1,v)-(n-sum(cats[i][2] for i in E)),0)
        for S in range(1,2**m-1):
            E=[i for i in range(m) if S>>i&1]; A.append([-(0<sum(a in E for a in t)<3) for t in T]); b.append(-cu(E))
        Aeq=[[t.count(i) for t in T] for i in range(m)]; beq=[n*x[1]-2*x[2] for x in cats]
        nm=[x[0] for x in cats]; yi=[i for i in range(m) if nm[i][0]=='Y']; si=[i for i in range(m) if nm[i][0]=='S']; ri=[i for i in range(m) if nm[i][0]=='R']
        inB=[not any(a in ri for a in t) and all(t.count(y)<=1 for y in yi) and any(a in si for a in t) or (False) for t in T]
        # objective: mostly minimise incidence outside B
        cost=[random.random()*(0 if inB[k] else sum(a in si for a in t))+.05*random.random() for k,t in enumerate(T)]
        r=linprog(cost,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=(0,None),method='highs')
        if r.status!=0: continue
        ok+=1; x=r.x
        C=lambda i:sum(x[k]*t.count(i) for k,t in enumerate(T) if not inB[k])
        c1=C(nm.index('S1')) if 'S1' in nm else 0; c2=C(nm.index('S2')) if 'S2' in nm else 0; cc=c1+c2
        TT={y:sum(x[k]*t.count(y) for k,t in enumerate(T) if inB[k]) for y in yi}; q={y:sum(x[k] for k,t in enumerate(T) if t.count(y)==2) for y in yi}
        dg={y:n*cats[y][1]-2*cats[y][2] for y in yi}
        for sub in range(2**len(yi)):
            U=[y for i,y in enumerate(yi) if sub>>i&1]
            if len(si)+len(U)==m: continue
            lhs=cc+sum(dg[y]-TT[y]-q[y] for y in U)+sum(TT[y] for y in yi if y not in U)-cu(si+U); worst=min(worst,lhs)
        if c1 is not None and s1 and m>1:
            i=nm.index('S1'); worst=min(worst,c1+((2*n-2)*s2-c2)+sum(TT.values())-cu([i]))
        if s2: i=nm.index('S2'); worst=min(worst,c2+(n*s1-c1)+sum(TT.values())-cu([i]))
        al=s1+2*s2; k=sum(cats[y][1] for y in yi); mk=min([cats[y][1] for y in yi]) if len(yi)==2 else 0
        worst=min(worst,c1-s1*(n+1-al-mk),c2-s2*(2*n-2-2*(al-2)-2*mk))
        rr=r1+2*pR; worst=min(worst,cc-(rr*n-2*pR-.5*rr*k-1.5*(rr*(rr-1)/2-pR)))
    print(n,N,'configurations; least slack',round(worst,6))
for n in (3,5,7,9): run(n,400)
