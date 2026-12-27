# count_small.py 7 7 "rel & rel" E1 F : count for a loop with few points. E1 = triples with exactly one point on the loop, F = largest value of q1+p to exclude.
# n runs from 2 to the largest n with 7 (2n)^2 <= 4 (F+E1) sum_j (2n-b_j)+ ; step3.py gives the coincidences and the table G.
import sys
import os;sys.path.insert(0,".");from step3 import *
S=[] if sys.argv[3]=='none' else sys.argv[3].split(' & ');E1=int(sys.argv[4]);F=int(sys.argv[5]);skip=int(sys.argv[6]) if len(sys.argv)>6 else 0
B=pairsB_all();can=lambda r:canon(reduce(parts(r)))
cA,cB=(classes(set().union(*[(pairsA(r),B.get(can(r),set()))[i] for r in S])) for i in(0,1))
same=len(set(zip(cA,cB)))==len(set(cA))==len(set(cB));G=table(cA);b2=len(set(cA));P=F+E1;rho=4*P/m/b2
nm=max(n for n in range(1,b2//2+1) if m*4*n*n<=4*P*sum(max(0,2*n-b) for b in(1,2*m+1)))
INF=10**9;cur={(0,0):0};bad=[];margin=INF;cases=0
for n in range(1,nm+1):
    nx={}
    for (z0,b0),v in cur.items():
        for (z,b),g in G.items():
            if z0+z<=max(F,m) and nx.get((z0+z,b0+b),INF)>v+g:nx[z0+z,b0+b]=v+g
    cur=nx
    if n==1:continue
    for q1 in range(F+1):
        for p in range(F-q1+1):
            for e in range(E1+1):
                t=m*n-2*e-2*p-q1
                if t<0 or t%3 or t//3*3+e+p>n*(n-1)//2:continue
                cases+=1;v=cur.get((q1,t),INF);margin=min(margin,v-n*n)
                if v<=n*n:bad.append((n,q1,p,e))
print(f"{sys.argv[3]}: b(2)={b2}, methods agree {same}, P <= {P}, rho={rho:.3f} (needs <= 0.4), n <= {nm}, {cases} cases, least sum G - n^2 = {margin}, not contradicted: {len(bad)} {bad[:12]}")
