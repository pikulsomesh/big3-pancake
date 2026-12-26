# worst-case credit of a big block (m=1). prints min(credit-need); must be >=0
from scipy.optimize import linprog
import itertools
V=['C','w']; per=['k','q','e','ti','to','l','F']
def run(j,parity,kinds,signs,Csmall):
    names=['C','w']+[f'{p}{i}' for i in range(j) for p in per]; ix={n:i for i,n in enumerate(names)}
    A=[];b=[];Ae=[];be=[]
    def ge(d,c): A.append([-d.get(n,0) for n in names]);b.append(-c)
    def eq(d,c): Ae.append([d.get(n,0) for n in names]);be.append(c)
    obj={'C':1};const=j-(2 if parity==0 else 1)
    for i in range(j):
        k,q,e,ti,to,l,F=[f'{p}{i}' for p in per]
        eq({k:1,q:-2,e:-3,ti:-1,to:-1,l:-1},0)
        ge({q:1,to:1,l:1,F:-1,'w':-1 if j==2 else 0},0)
        kd=kinds[i]; f={k:2,q:-3,e:-3,ti:-1,to:-1}  # f = this -2
        if kd=='4': ge({k:1},4); obj[ti]=obj.get(ti,0)+.5
        else:
            K=int(kd[0]); eq({k:1},K); ge({q:-1,e:-3},-(1/3)*K*(K-1)/2)
            if K==2: eq({e:1},0)
            s=signs[i]
            if K==2:
                if s=='pos': ge(f,2)
                else:
                    ge({a:-x for a,x in f.items()},-2)
                    h=1 if s=='b1' else .5
                    if s=='b1': eq({to:1},0)
                    for a,x in f.items(): obj[a]=obj.get(a,0)+h*x
                    const-=2*h
            else:
                if s=='lo': ge({ti:-1},-1)
                else:
                    ge({ti:1},1)
                    for a,x in f.items(): obj[a]=obj.get(a,0)+.5*x
                    const-=1
    if j==1:
        if parity==0: ge({'C':1,'ti0':1},2)
        if kinds[0]!='4': ge({'C':1,'F0':1},2)
    else:
        if not Csmall: ge({'C':1},1)
        else: ge({'C':-1},-1); ge({'C':1,'ti0':1,'ti1':1},2)
        if '4' not in kinds: ge({'C':1,'F0':1,'F1':1},2)
        ge({'C':1,'F0':1,'ti1':1,'w':1},2); ge({'C':1,'F1':1,'ti0':1,'w':1},2)
    r=linprog([obj.get(n,0) for n in names],A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(0,None)]*len(names))
    return (r.fun+const if r.status==0 else r.message[:30]), (dict(zip(names,r.x.round(3))) if r.status==0 else None)
S={'2':['pos','b1','b2'],'3':['lo','hi'],'4':['-']}
for j in (1,2):
  for par in (0,1):
    for ks in itertools.combinations_with_replacement('234',j):
      for sg in itertools.product(*[S[k] for k in ks]):
        for cs in ([True] if j==1 else [True,False]):
          v,x=run(j,par,ks,sg,cs)
          print(j,'even' if par==0 else 'odd',ks,sg,cs,v if isinstance(v,str) else round(v,4), x if not isinstance(v,str) and v<-1e-9 else '')
