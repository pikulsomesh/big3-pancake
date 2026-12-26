# independent check: python3 check_cycle.py edges.txt cycle.txt
import sys
f=open(sys.argv[1]).read().split(); n=int(f[2]); e=list(map(int,f[4:]))
E={frozenset(e[i:i+2]) for i in range(0,len(e),2)}
c=list(map(int,open(sys.argv[2]).read().split()))
assert len(E)==int(f[3])==3*n//2 and sorted(c)==list(range(1,n+1)) and all(frozenset((c[i-1],c[i])) in E for i in range(n))
print("ok",f[1],n)
