# sets S (side 1) that are accepted with dropped triples
from link import *
l,m=map(int,sys.argv[1:3]);W1,W2,v=load(l,m);A=Side(l,m,W1);B=Side(m,l,W2)
LK={1:[],2:[]}
for x in (open(f'links_{l}_{m}.in') if os.path.exists(f'links_{l}_{m}.in') else []):
    y=x.rstrip('\n').split('|');f=lambda q:(q[0],int(q[1:]));LK[int(y[0])].append((tuple(y[1].split(';')),tuple(q for q in y[2].split(';') if q),f(y[3]),f(y[4]),eval(y[5])))
shut=lambda n:v[n].startswith('excl') or v[n].startswith('fini')
C1=cliques(W1,lambda a,b:not shut(f'1:{a}&1:{b}'));n={}
for S in C1:
    X=A.analyse(S)
    if isinstance(X,str) or not S:
        n[X if S else 'empty']=n.get(X if S else 'empty',0)+1;continue
    d=len(X[3])//2;n[d]=n.get(d,0)+1
    if d:print(S,'dropped',[a+A.D[b] for a,b in X[3]],verdict(A,S,(),LK[1],1),[x[1] for x in LK[1] if set(x[0])<=set(S)][:5])
print(n)
