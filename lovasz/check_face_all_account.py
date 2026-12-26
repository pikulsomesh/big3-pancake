# Test of the identity (1), the master inequality (2), and of the block claims, on real triple systems with random partitions.
# python3 check_face_all_account.py seconds seed
import random,sys,time
from fractions import Fraction as Fr
from collections import defaultdict,Counter
from check_face_all import sk,phi
secs,seed=float(sys.argv[1]),int(sys.argv[2]); R=random.Random(seed)
def mul(g,h): return tuple(h[x] for x in g)
def order(g):
    e=tuple(range(len(g)));h=g;k=1
    while h!=e:h=mul(h,g);k+=1
    return k
def group(gens,mx):
    e=tuple(range(len(gens[0])));ix={e:0};el=[e];nb=[]
    for x in el:
        r=[]
        for g in gens:
            y=mul(x,g)
            if y not in ix:
                ix[y]=len(el);el.append(y)
                if len(el)>mx:return None
            r.append(ix[y])
        nb.append(r)
    return nb
def inv(N):
    p=list(range(N));s=p[:];R.shuffle(s)
    for j in range(R.randint(1,N//2)):p[s[2*j]],p[s[2*j+1]]=s[2*j+1],s[2*j]
    return tuple(p)
def system():
    while True:
        N=R.choice([7,8,9]);g=[inv(N) for _ in range(3)]
        if len(set(g))<3 or order(mul(g[0],g[1]))!=3:continue
        m=order(mul(g[1],g[2]))
        if m<6:continue
        nb=group(g,6000)
        if not nb:continue
        n=len(nb);pt=[-1]*n;v=0
        for x in range(n):
            if pt[x]<0:
                u=x
                while True:
                    pt[u]=v;u=nb[u][2];pt[u]=v;u=nb[u][1]
                    if u==x:break
                v+=1
        if v%2 or v<14:continue
        tr=[];seen=set()
        for x in range(n):
            if x in seen:continue
            u=x
            for _ in range(3):
                seen.add(u);u=nb[u][0];seen.add(u);u=nb[u][1]
            tr.append((pt[x],pt[nb[x][0]],pt[nb[nb[x][1]][0]]))
        if any(len(set(t))<3 for t in tr):continue
        G=[set() for _ in range(v)]
        for t in tr:
            for i in t:G[i]|=set(t)-{i}
        d=len(G[0])
        if d<12:continue
        return v,d,Fr(2*m,d),tr,G
cnt=Counter()
def test(v,d,mu,tr,G):
    n=Fr(d,2);l=R.choice([x for x in range(4,int(n)+1,2)])
    # S: clustered
    S=[R.randrange(v)]
    mode=R.random()
    while len(S)<l:
        if mode<.2:x=R.randrange(v)
        else:x=max(range(v),key=lambda x:(sum(x in G[s] for s in S) if x not in S else -9)+R.random()*(.5 if mode<.7 else 2))
        if x not in S:S.append(x)
    S=set(S);U=[x for x in range(v) if x not in S]
    # partition: Y0 = S + some, a few parts, many singles
    part={x:0 for x in S};k=1;rest=U[:];R.shuffle(rest)
    style=R.random()
    kap=R.choice([0,0,0,1,2,R.randint(0,max(1,len(U)//3))])
    for x in rest[:kap]:part[x]=0
    rest=rest[kap:]
    if style<.5:      # one or two large connected parts
        for _ in range(R.randint(0,2)):
            if not rest:break
            c=[rest[0]];sz=R.randint(1,max(1,len(rest)))
            while len(c)<sz:
                y=max((y for y in rest if y not in c),key=lambda y:sum(y in G[z] for z in c)+R.random(),default=None)
                if y is None:break
                c.append(y)
            for y in c:part[y]=k
            k+=1;rest=[y for y in rest if y not in c]
    if style>.3:
        while rest and R.random()<.8:
            sz=R.choice([2,2,3,4]);c=rest[:sz];rest=rest[sz:]
            for y in c:part[y]=k
            k+=1
    for y in rest:part[y]=k;k+=1
    P=defaultdict(set)
    for x in part:P[part[x]].add(x)
    ub=[t for t in tr if sum(x in S for x in t)<2];bt=[t for t in tr if sum(x in S for x in t)==2]
    B=[]
    for t in ub:
        s=frozenset(part[x] for x in t)
        if len(s)==3:B.append(set(s))
    ch=True;Bl=[]
    for s in set(map(frozenset,B)):
        s=set(s)
        while True:
            hit=[q for q in Bl if len(q&s)>=2]
            if not hit:break
            for q in hit:s|=q;Bl.remove(q)
        Bl.append(s)
    bl=Counter()
    for t in bt:
        for x in t:
            if x not in S:bl[x]+=1
    bl={x:Fr(bl[x])/mu for x in U};p=sum(bl.values())
    q=Counter();g=Counter();q2=Fr(0);q1=Fr(0);tQ=Counter();T=Counter();tauQ=Counter()
    for t in ub:
        s=[part[x] for x in t];st=set(s)
        if len(st)==2:
            c=Counter(s);h=[a for a in c if c[a]==2][0];o=[a for a in c if c[a]==1][0]
            q[h]+=1/mu;g[o]+=1/mu
            if h==0:
                if any(x in S for x in t):q1+=1/mu
                else:q2+=1/mu
        elif len(st)==3:
            i=[i for i,b in enumerate(Bl) if st<=b];assert len(i)==1;i=i[0]
            for x in t:
                tQ[part[x],i]+=1/mu
                if part[x]==0 and x not in S:tauQ[i]+=1/mu
    single={a for a in P if a!=0 and len(P[a])==1};ords={a for a in P if a!=0 and len(P[a])>=2}
    cQ=[len(b)-2 if len(b)%2==0 else len(b)-1 for b in Bl]
    kapp=len(P[0])-l
    Delta=n*(kapp+2)-n*len(single)+sum(n*(len(P[a])-2) for a in ords)+n*sum(cQ)
    blp={a:bl[next(iter(P[a]))] for a in single}
    TB=[sum(tQ[a,i] for a in b if a in single) for i,b in enumerate(Bl)]
    rhs=n*(kapp+2)+g[0]-q1-q2+sum(n*(len(P[a])-2)+g[a]-q[a] for a in ords)+sum(n*cQ[i]-TB[i] for i in range(len(Bl)))-sum(blp.values())
    assert rhs==Delta,(rhs,Delta);cnt['identity (1)']+=1
    assert q1+2*q2+sum(tauQ.values())<=n*kapp
    for th in {Fr(4)/(n-1),Fr(1),Fr(1,2),Fr(0)}:
        om=2-th
        val=2*n+g[0]+th*q2-th*sum(blp.values())+sum(n*(len(P[a])-2)+g[a]-om*q[a] for a in ords)
        burden={};
        ss={a:max(Fr(0),sk(n,om,len(P[a]))) for a in ords if len(P[a])>=3} if th>=Fr(4)/(n-1) else {}
        for a in ords:
            V=n*(len(P[a])-2)+g[a]-om*q[a]
            if len(P[a])==2:
                if V<=0:
                    inb=[i for i,b in enumerate(Bl) if a in b];assert inb
                    burden[a]=(min(inb,key=lambda i:0 in Bl[i]),-V)
            elif a in ss: assert V>0 and V>=ss[a]*sum(tQ[a,i] for i,b in enumerate(Bl) if a in b);cnt['share']+=1
        for i,b in enumerate(Bl):
            sg=[a for a in b if a in single];C=sum(n-blp[a]-tQ[a,i] for a in sg);assert C>=0
            H=n*(cQ[i]-len(sg))+C+th*sum(blp[a] for a in sg)
            if 0 in b:val+=H+tauQ[i]
            else:
                A=n*cQ[i]-om*TB[i];val+=max(A,H)
                if th>=Fr(4)/(n-1):
                    w=max(A,H)-sum(u for (j,u) in burden.values() if j==i)+sum(ss[a]*tQ[a,i] for a in b if a in ss)
                    pos = w>0 or (w==0 and all(blp[a]==0 for a in sg))
                    # claim needs theta>=2n/p as well (or theta=1)
                    if th==1 or (p>=2*n and th>=2*n/p):
                        assert pos,(w,n,l,p,th,b);cnt['block value']+=1
                        cnt['  block with h>=1 ordinary']+= any(a in ords for a in b)
                        if len(sg)>=phi(d)[1]:cnt['  block with b>=k0']+=1
        assert Delta>=val,(Delta,val,th);cnt['master (2)']+=1
    assert Delta>0;cnt['Delta>0']+=1
    if p>=2*n-1:cnt['p>=d-1']+=1
t0=time.time()
while time.time()-t0<secs:
    s=system()
    for _ in range(40):test(*s)
print(dict(cnt))
