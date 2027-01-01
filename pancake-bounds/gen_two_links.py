# certificates: state = linked cuts only, built from the end of the row backwards; quiet cuts put in for the final list
from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
def rv(A): return tuple((i,1-b) for i,b in reversed(A))
def adj(L,s,t):
    for x,y in zip(L,L[1:]):
        lo=(x[0],1-x[1]);up=y
        if (lo==s and up==t) or (lo==t and up==s): return True
    return False
def find(k,links):
    part={c for a,b in links for c in(a[0],b[0])}
    seen=set()
    def rec(i,K):           # K full list after visits i..k-1
        if i<0: return []
        red=tuple(x for j,x in enumerate((y if y[0] in part else 'q') for y in K) if x!='q' or j==0 or K[j-1][0] in part)
        if (i,red) in seen: return None
        seen.add((i,red))
        for p in range(len(K)+1):
            N=rv(K[:p])+((i,1),)+K[p:]
            if all(adj(tuple(x for x in N if x[0] in part),a,b) and adj(N,a,b) for a,b in links if a[0]>=i and b[0]>=i):
                r=rec(i-1,N)
                if r is not None: return r+[p]
        return None
    return rec(k-1,())
MS=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
out=[];bad=0
for q0 in range(5):
  T=[]
  for q1 in range(5):
    for q2 in range(5):
      for M in MS:
        for h in range(5):
          c=[0,q0+1,q0+q1+2,q0+q1+q2+3];k=c[3]+1
          if any(c[b]-c[a]<3 for a,b in M): T.append('[]');continue
          e=[0 if i<h else 1 for i in range(4)];L=[((c[a],e[a]),(c[b],e[b])) for a,b in M]
          r=find(k,L);d=0
          if r is None:
              r=find(k,[((k-1-a[0],1-a[1]),(k-1-b[0],1-b[1])) for a,b in L]);d=1
          if r is None: bad+=1;print('BAD',c,M,h);continue
          T.append(str([d]+r).replace(' ',''))
  out.append(T)
print('bad',bad)
with open('lean/PancakeBounds/RowLossData.lean','w') as f:
    f.write('''/-!
# Certificates for rows with two long links

Found by a search (`gen_two_links.py`); checked by the kernel in `RowLoss.lean`. One entry for each pair of
links, `[]` if a link has span one or two. The first number is the direction, the others say how many
cuts lie above each visit when it is put in, from the first visit to the last.
-/

namespace Pancake.Rows
''')
    for q,T in enumerate(out):
        f.write(f'def twoCert{q} : List (List ℕ) := [\n'.replace('ℕ','Nat'));line='  '
        for i,x in enumerate(T):
            x+=',' if i<len(T)-1 else ']'
            if len(line)+len(x)>108: f.write(line+'\n');line='  '
            line+=x
        f.write(line+'\n')
    f.write('def twoCert : List (List (List Nat)) := [twoCert0, twoCert1, twoCert2, twoCert3, twoCert4]\nend Pancake.Rows\n')
