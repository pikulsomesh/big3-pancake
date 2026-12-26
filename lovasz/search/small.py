import itertools
def lcf(s,r):
    n=len(s)*r; E={frozenset((i,(i+1)%n)) for i in range(n)}|{frozenset((i,(i+s[i%len(s)])%n)) for i in range(n)}; return n,E
def gp(n,k): return 2*n,{frozenset(x) for i in range(n) for x in ((i,(i+1)%n),(i,n+i),(n+i,n+(i+k)%n))}
def cox():
    T=[t for t in itertools.combinations(range(7),3) if t not in {tuple(sorted(((i)%7,(i+1)%7,(i+3)%7))) for i in range(7)}]
    return 28,{frozenset((a,b)) for a in range(28) for b in range(a) if not set(T[a])&set(T[b])}
def trunc(g):
    n,E=g; c=[0]*n; F={frozenset((3*v+i,3*v+j)) for v in range(n) for i in range(3) for j in range(i)}
    for e in E:
        u,v=e; F.add(frozenset((3*u+c[u],3*v+c[v]))); c[u]+=1; c[v]+=1
    return 3*n,F
L=[("K4",lcf([2],4)),("K33",lcf([3],6)),("cube",lcf([3,-3],4)),("Petersen",gp(5,2)),("Heawood",lcf([5,-5],7)),("MobiusKantor",lcf([5,-5],8)),("Pappus",lcf([5,7,-7,7,-7,-5],3)),("dodecahedron",gp(10,2)),("Desargues",gp(10,3)),("Nauru",lcf([5,-9,7,-7,9,-5],4)),("F26A",lcf([-7,7],13)),("Coxeter",cox()),("Tutte8",lcf([-13,-9,7,-7,9,13],5)),("Dyck",lcf([5,-5,13,-13],8)),("F38A",lcf([15,-15],19)),("T(Petersen)",trunc(gp(5,2)))]
for m,(n,E) in L: print(m,n,*[x for e in E for x in e])
