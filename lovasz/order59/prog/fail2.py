# like solve, but dropped triples only allowed for relations in GOOD (M1 shown)
from link import *
l,m=map(int,sys.argv[1:3]);GOOD=set(sys.argv[3].split(',')) if len(sys.argv)>3 else set()
W1,W2,v=load(l,m);A,B=Side(l,m,W1),Side(m,l,W2);LK={1:[],2:[]}
for x in open(f'links_{l}_{m}.in'):
    y=x.rstrip('\n').split('|');f=lambda q:(q[0],int(q[1:]));LK[int(y[0])].append((tuple(y[1].split(';')),tuple(q for q in y[2].split(';') if q),f(y[3]),f(y[4]),eval(y[5])))
shut=lambda n:v[n].startswith('excl') or v[n].startswith('fini')
C1=cliques(W1,lambda a,b:not shut(f'1:{a}&1:{b}'));C2=cliques(W2,lambda a,b:not shut(f'2:{a}&2:{b}'))
X={(a,b) for a in W1 for b in W2 if not shut(f'1:{a}&2:{b}')}
def vd(sd,S,T,L):
    r=verdict(sd,S,T,L,1)
    if r!='ok' or not S:return r
    dr=[w for w in S if not isinstance(sd.analyse((w,)),str) and len(sd.analyse((w,))[3])]
    n=len(sd.analyse(S)[3]) if not isinstance(sd.analyse(S),str) else 0
    if n and not(set(dr)<=GOOD):return 'M1'
    return r
F=[];used=set()
for S in C1:
    a0=vd(A,S,(),LK[1])
    if a0=='ok':continue
    for T in C2:
        if any((a,b) not in X for a in S for b in T):continue
        b0=vd(B,T,(),LK[2])
        if b0=='ok':continue
        a,b=vd(A,S,T,LK[1]),vd(B,T,S,LK[2])
        if a!='ok' and b!='ok':F.append((S,T,a,b))
F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
for x in F:
    if not any(set(y[0])<=set(x[0]) and set(y[1])<=set(x[1]) for y in mn):mn.append(x)
print('failing',len(F),'minimal',len(mn))
for x in mn:print(x)
