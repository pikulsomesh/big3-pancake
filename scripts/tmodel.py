# Check the "carrier" reformulation: with S a set of (x, bracelet K), define on sequences s of [n]:
#   T(s) = s2..sn s1          if (s1, bracelet(s2..sn)) not in S
#   T(s) = s3..sn s2 s1       if it is in S
# Claim: switching on S gives a Hamilton cycle  <=>  T has exactly 2 cycles (one per direction).
import itertools, sys
from rule import canon_br, count_cycles
from extract import extractS
def T_cycles(n,S):
    seen=set(); cyc=0; lens=[]
    for p in itertools.permutations(range(1,n+1)):
        if p in seen: continue
        cyc+=1; q=p; L=0
        while True:
            seen.add(q); L+=1
            key=(q[0],canon_br(q[1:]))
            q = q[1:]+q[:1] if key not in S else q[2:]+(q[1],q[0])
            if q==p: break
        lens.append(L)
    return cyc,sorted(set(lens))
import random
for n in (5,6,7,8):
    S,_,_=extractS(n,f'gham_{n}.txt')
    print('n',n,'graph cycles',count_cycles(n,S),'T cycles',T_cycles(n,S))
    # random S: compare counts
    allK=[(k[0],k[1]) for k in {(p[-1],canon_br(p[:-1])) for p in itertools.permutations(range(1,n+1))}]
    for t in range(3):
        R=set(random.sample(allK,len(allK)//3))
        print('   random S: graph',count_cycles(n,R),'T',T_cycles(n,R)[0])
