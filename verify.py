# Independent verifier: reads a flip sequence (digits 0/1/2 = reverse top n, n-1, n-2),
# applies it to the identity and checks every permutation is visited exactly once and the walk closes.
import sys, math
n=int(sys.argv[1]); s=open(sys.argv[2]).read().strip()
fl=[n,n-1,n-2]; p=list(range(n)); start=tuple(p); seen=set()
for c in s:
    t=tuple(p)
    if t in seen: print('REPEAT'); sys.exit(1)
    seen.add(t); k=fl[int(c)]; p[:k]=p[:k][::-1]
print('n',n,'steps',len(s),'distinct',len(seen),'n!',math.factorial(n),'closes',tuple(p)==start,
      'VALID' if len(seen)==math.factorial(n)==len(s) and tuple(p)==start else 'INVALID')
