# solve.py l m budget_seconds : closes open pairs with larger tables, then searches links until no state fails; appends to links_l_m.in
from link import *
import time
from collections import Counter
l,m=map(int,sys.argv[1:3]);T0=time.time();bud=float(sys.argv[3]);D1=int(os.environ.get('D1','1'));D2=int(os.environ.get('D2','0'))
W1,W2,v=load(l,m);LF=f'links_{l}_{m}.in'
if not os.path.exists(f'WPX_{l}_{m}.v'):
    N=[n for n,x in v.items() if x=='open'];sp=lambda n:[(w[2:] if w[0]=='1' else sw(w[2:])) for w in n.split('&')]
    u=ex(l,m,[(n,rels(sp(n))) for n in N],20000000);open(f'WPX_{l}_{m}.v','w').write(''.join(n+'\t'+x+'\n' for n,x in u.items() if x!='open'));print('larger tables',Counter(x[:4] for x in u.values()),round(time.time()-T0),flush=True);v.update({n:x for n,x in u.items() if x!='open'})
A,B=Side(l,m,W1),Side(m,l,W2);SD={1:(A,l,m,D1),2:(B,m,l,D2)};LK={1:[],2:[]};fmt=lambda e:e[0]+str(e[1])
def rd():
    if os.path.exists(LF):
        for x in open(LF):
            y=x.rstrip('\n').split('|');f=lambda q:(q[0],int(q[1:]));LK[int(y[0])].append((tuple(y[1].split(';')),tuple(q for q in y[2].split(';') if q),f(y[3]),f(y[4]),eval(y[5])))
rd()
def add(s,L):
    with open(LF,'a') as F:
        for o,q,a,b,h,w,u in L:F.write(f"{s}|{';'.join(o)}|{';'.join(q)}|{fmt(a)}|{fmt(b)}|{h}|{w}|{u}\n");LK[s].append((o,q,a,b,h))
def reduce_(s,own,oth,L):       # keep a small part of L that is enough
    sd,_,_,d=SD[s];base=LK[s];K=[]
    if verdict(sd,own,oth,base+[x[:5] for x in L],d)!='ok':
        # keep links that change the groups
        return L[:60]
    K=list(L)
    if len(K)>1:
        n=1
        while n<len(K) and verdict(sd,own,oth,base+[x[:5] for x in K[:n]],d)!='ok':n+=1
        K=K[:n]
    for x in list(K):
        R=[y for y in K if y is not x]
        if verdict(sd,own,oth,base+[y[:5] for y in R],d)=='ok':K=R
    return K
fin=True
shut=lambda n:v[n].startswith('excl') or v[n].startswith('fini')
C1=cliques(W1,lambda a,b:not shut(f'1:{a}&1:{b}'));C2=cliques(W2,lambda a,b:not shut(f'2:{a}&2:{b}'))
X={(a,b) for a in W1 for b in W2 if not shut(f'1:{a}&2:{b}')}
def failing():
    V1={S:verdict(A,S,(),LK[1],D1) for S in C1};V2={S:verdict(B,S,(),LK[2],D2) for S in C2};F=[]
    for S in C1:
        if V1[S]=='ok':continue
        for T in C2:
            if V2[T]=='ok' or any((a,b) not in X for a in S for b in T):continue
            a,b=verdict(A,S,T,LK[1],D1),verdict(B,T,S,LK[2],D2)
            if a!='ok' and b!='ok':F.append((S,T,a,b))
    F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
    for x in F:
        if not any(set(y[0])<=set(x[0]) and set(y[1])<=set(x[1]) for y in mn):mn.append(x)
    return F,mn
print('W',len(W1),len(W2),'sets',len(C1),len(C2),'cross open',len(X));F,mn=failing();print('failing',len(F),'minimal',len(mn),flush=True)
def attempt(job):
    s,own,oth,rows,lt,sec,md=job;sd,a,b,d=SD[s];L,info=find(a,b,sd,own,oth,rows,lt,sec,md);return s,own,oth,L,info
def run(jobs):
    ok=set()
    with ThreadPoolExecutor(2) as e:
        for s,own,oth,L,info in e.map(attempt,jobs):
            sd,_,_,d=SD[s];r=verdict(sd,own,oth,LK[s]+[x[:5] for x in L],d) 
            if r=='ok':add(s,reduce_(s,own,oth,L));ok.add((s,own,oth))
            elif time.time()-T0>bud:break
    return ok
for lev,(rows,lt,sec,md) in enumerate([(1000000,40000,6,4),(3000000,400000,25,4),(6000000,4000000,60,5)]):
    if not mn or time.time()-T0>bud:break
    J=[]
    for s in(1,2):
        k=0 if s==1 else 1
        for w in sorted({w for x in mn for w in x[k]}):
            if verdict(SD[s][0],(w,),(),LK[s],SD[s][3]) in('parity','no arc'):J.append((s,(w,),(),rows,lt,sec,md))
    if lev<2:
        r=run(J);F,mn=failing();print(f'level {lev}: single {len(J)} solved {len(r)}; failing {len(F)} minimal {len(mn)}',round(time.time()-T0),flush=True)
    J=[]
    for S,T,a,b in mn:
        if a in('parity','no arc'):J.append((1,S,T,rows,lt,sec,md))
        if b in('parity','no arc'):J.append((2,T,S,rows,lt,sec,md))
    if time.time()-T0+len(J)*sec/2>bud+60:J=J[:int(max(0,bud+60-time.time()+T0)*2/sec)]
    r=run(J);F,mn=failing();print(f'level {lev}: pairs {len(J)} solved {len(r)}; failing {len(F)} minimal {len(mn)}',round(time.time()-T0),flush=True)
for x in mn:print('  ',' '.join(x[0]),'/',' '.join(x[1]),'|',x[2],'|',x[3])
