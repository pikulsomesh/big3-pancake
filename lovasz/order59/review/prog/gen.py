import sys
from l59 import *
rows=lambda f:[x.rstrip('\n').split('\t') for x in open(DIR+f) if x.strip() and x[0]!='#']
tag=f'{l}_{m}'
tau,P=getP();seen,orb=orbits(P)
print(tag,'T',[len(T[r]) for r in(2,3,4)],'trivial',sum(el(word(y))==E for r in T for y in T[r]),'P',len(P),'orbits',len(orb))
J=open(f'j{tag}.txt','w')
for r in(2,3,4):
    R={canon(ypart(x[0])):x[2] for x in rows(f'T_{tag}_{r}.out')};print(' T',r,'same',set(R)==set(T[r]),len(R))
    for y in T[r]:J.write(f"T{r}:{word(y)} {R[y].replace(' ','_')}|{word(y)}\n")
W={}
for x in rows(f'W_{tag}.v'):
    o=seen[el(x[0])];assert o not in W;W[o]=x
print(' W same',len(W)==len(orb))
for o,(p,v) in W.items():J.write(f"W:{p} {v.replace(' ','_')}|{';'.join(rel(p))}\n")
