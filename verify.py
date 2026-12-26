# Independent verifier: reads a flip sequence (digits 0/1/2 = reverse top n, n-1, n-2),
# applies it to the identity and checks every permutation is visited exactly once and the walk closes.
import sys, math, lzma
n=int(sys.argv[1]); path=sys.argv[2]
s=(lzma.open(path,'rt') if path.endswith('.xz') else open(path)).read().strip()
fl=[n,n-1,n-2]; p=list(range(n)); start=tuple(p); seen=set()
# memory note: n=11 needs ~6 GB with tuples; use verify_fast.c for n>=11
for c in s:
    t=tuple(p)
    if t in seen: print('REPEAT'); sys.exit(1)
    seen.add(t); k=fl[int(c)]; p[:k]=p[:k][::-1]
print('n',n,'steps',len(s),'distinct',len(seen),'n!',math.factorial(n),'closes',tuple(p)==start,
      'VALID' if len(seen)==math.factorial(n)==len(s) and tuple(p)==start else 'INVALID')
