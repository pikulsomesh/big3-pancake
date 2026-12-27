# count_T.py: the two counts for Theorem M, for all sets in in/sets.in (run in the folder order77). Uses step3.py for the coincidences, the table G and the size estimate.
# (A) sets B with f <= 6: f = p+q1, D <= min(f,n) dropped triples, e <= 9f, 7n = 3tau+2e+2p+q1+D, sum of z = q1+D, sum of beta = 3tau; n >= 3
# (B) sets with P <= 13+min(13,n) leaving triples if n < 6, P <= 26 if n >= 6: 7n = 3tau+2p+q1, P = p+q1, sum of z = q1; n >= 3
import sys;sys.path.insert(0,'.');sys.dont_write_bytecode=True;sys.argv=['x','7','7'];from step3 import *
B=pairsB_all();can=lambda r:canon(reduce(parts(r)));memo={};INF=10**9;tot=[0,0];least=[INF,INF];mb=INF;bad=0
sets=[x.strip() for x in open('in/sets.in')]
for ln in sets:
    S=[] if ln=='none' else ln.split(' & ')
    for r in S:
        if r not in memo:memo[r]=(pairsA(r),B.get(can(r),set()))
    cA,cB=(classes(set().union(*[memo[r][i] for r in S])) for i in(0,1));assert len(set(zip(cA,cB)))==len(set(cA))==len(set(cB))
    G=table2(cA) if 'table2' in globals() else table(cA);b2=len(set(cA));mb=min(mb,b2)
    G={**G};nA={f:max(size(f,b2)) for f in range(1,7)}
    nB=max(n for n in range(1,b2//2+1) if m*4*n*n<=4*26*sum(max(0,2*n-b) for b in(1,2*m+1)));assert 4*26/7/b2<=0.4
    cur={(0,0):0}
    for n in range(1,max(max(nA.values()),nB)+1):
        nx={}
        for (z0,b0),v in cur.items():
            for (z,b),g in G.items():
                if z0+z<=26 and nx.get((z0+z,b0+b),INF)>v+g:nx[z0+z,b0+b]=v+g
        cur=nx
        if n<3:continue
        C=set()
        for f in range(1,7):
            if n>nA[f]:continue
            for q1 in range(f+1):
                for D_ in range(min(f,n)+1):
                    for e in range(9*f+1):
                        t=m*n-2*e-2*(f-q1)-q1-D_
                        if t>=0 and t%3==0 and t+e+f-q1<=n*(n-1)//2:C.add((0,q1+D_,t))
        if n<=nB:
            for P in range((13+n if n<6 else 26)+1):
                for q1 in range(P+1):
                    t=m*n-2*(P-q1)-q1
                    if t>=0 and t%3==0 and t+P-q1<=n*(n-1)//2:C.add((1,q1,t))
        for w,z,t in C:
            tot[w]+=1;v=cur.get((z,t),INF);least[w]=min(least[w],v-n*n)
            if v<=n*n:bad+=1;print('NOT CONTRADICTED',ln,'AB'[w],n,z,t,v)
print(len(sets),'sets, least b(2) =',mb,'; cases (A), (B):',tot,'; least sum G - n^2:',least,'; largest n in (B):',nB,'; not contradicted:',bad)
