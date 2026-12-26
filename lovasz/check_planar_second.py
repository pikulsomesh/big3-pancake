import numpy as np, random, sys
from math import pi,cos
from collections import defaultdict
from multiprocessing import Pool
LIM=140000;CC=2
def run(ml):
    m,l=ml; random.seed(m*100+l)
    B=np.eye(3)
    for i,j,q in((0,1,3),(1,2,m),(0,2,l)): B[i,j]=B[j,i]=-cos(pi/q)
    s=[]
    for i in range(3):
        r=np.eye(3); r[i,:]-=2*B[i,:]; s.append(r)
    key=lambda v:tuple(np.round(v,3)+0.0)
    Bi=np.linalg.inv(B); w=[Bi[:,i] for i in range(3)]  # w[i] fixed by the other two
    tau=s[0]@s[1]@s[0]@s[2]; ti=np.linalg.inv(tau)
    pw={0:np.eye(3)}
    for i in range(1,11): pw[i]=pw[i-1]@tau; pw[-i]=pw[1-i]@ti
    P=lambda g:key(g@w[0]); T=lambda g:key(g@w[2]); F=lambda g:key(g@w[1])
    full=lambda g:key(g@(w[0]+1.37*w[1]+2.11*w[2]))
    seen={};fr=[]
    for i in range(-CC,CC+1):
        k=full(pw[i]); seen[k]=(pw[i],0); fr.append(pw[i])
    d=0
    while len(seen)<LIM:
        d+=1;nx=[]
        for g in fr:
            for r in s:
                h=g@r;k=full(h)
                if k not in seen: seen[k]=(h,d);nx.append(h)
        fr=nx
    tp=defaultdict(set);pt=defaultdict(set);fp=defaultdict(set)
    for g,_ in seen.values():
        p,t=P(g),T(g); tp[t].add(p);pt[p].add(t);fp[F(g)].add(p)
    x={i:P(pw[i]) for i in range(-6,7)};y={i:P(pw[i]@s[0]) for i in range(-6,7)}
    Z=set(x.values())|set(y.values()); ring={T(pw[i]) for i in range(-6,7)}
    err=[]
    if len(Z)!=26: err.append('distinct')
    for t,ps in tp.items():
        if len(ps)>3: err.append('triple')
        if t not in ring and len(ps&Z)>1: err.append('14ii')
    Fi={F(pw[i]@s[0]@s[1]):{y[i-1+1],x[i+1],y[i+1]} for i in range(-5,5)}
    Gi={F(pw[i]@s[1]):{x[i],x[i+1]} for i in range(-5,5)}
    for f,ps in fp.items():
        c=ps&Z
        if f in Fi: ok= c==Fi[f]
        elif f in Gi: ok= c==Gi[f]
        else: ok= len(c)<=1 or any(z in (x[6],y[6],x[-6],y[-6],x[5],y[5],x[-5],y[-5]) for z in c)
        if not ok: err.append('14iii')
    # Lemma 16: even elements of the patch commuting with tau
    com=[g for g,_ in seen.values() if np.linalg.det(g)>0 and np.abs(g@tau-tau@g).max()<1e-6*np.abs(g).max()]
    ks={key(pw[i].ravel()) for i in pw}
    if any(key(g.ravel()) not in ks for g in com): err.append('16')
    # Lemma 15: annealing for small f
    good={p for p in pt if len(pt[p])==m and all(len(tp[t])==3 for t in pt[p]) and p not in Z}
    def f(S):
        ts=set().union(*(pt[p] for p in S))
        return sum(1 for t in ts if any(q not in S and q not in Z for q in tp[t]))
    best={}
    if not good: return m,l,"nogood",sorted(set(err)),len(com)
    near=[p for p in good if any(tp[t]&Z for t in pt[p])]
    for run_ in range(120):
        S={random.choice(near if random.random()<.8 else list(good))}
        for _ in range(28):
            cand={q for p in S for t in pt[p] for q in tp[t]}-S
            cand=[q for q in cand if q in good]
            if not cand:break
            if random.random()<.15:q=random.choice(cand)
            else:
                random.shuffle(cand);q=min(cand[:14],key=lambda q:f(S|{q}))
            S.add(q);v=f(S);best[len(S)]=min(best.get(len(S),9**9),v)
            if v<m: err.append('15')
    return m,l,d,len(seen),len(com),len(good),sorted(set(err)),[best.get(i) for i in(1,2,3,4,5,8,12,20,28)]
C=[(5,4),(5,5),(7,4),(5,7),(9,4),(7,7),(5,12)]
C=list(dict.fromkeys(C))
if __name__=='__main__':
    for r in Pool(4).imap_unordered(run,C,chunksize=1):print(r,flush=True)
