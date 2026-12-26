# Traces T0 (the rule of ../PROOF.md without its last gluing) and prints the order in which its cycles meet the
# states P_j = n, j, j+1, ... (printed +j) and their reversals, n, j-1, ..., j (printed -j, which is Q_(j-1)).
# Expected (Lemma 5), with m = n-1:  (+1 -2 +4 ... +m)  (+3)  (+2 -1 -m ... -4)  (-3), lengths adding up to n!.
import sys
def run(n):
    m=n-1; phi=lambda r: m if r in(1,3) else r-1
    def on(s):
        x=s[0]
        if x<=2 or x==n: return False
        K=s[1:]; i=K.index(n); L=K[i+1:]+K[:i]
        if L.index(1)>L.index(2): L=L[::-1]
        return x==phi(L[0])
    def T(s): return s[2:]+(s[1],s[0]) if on(s) else s[1:]+s[:1]
    rho=lambda j: tuple((j-1+i)%m+1 for i in range(m))
    Z={(n,)+rho(j):f"+{j}" for j in range(1,m+1)}; Z.update({(n,)+rho(j)[::-1]:f"-{j}" for j in range(1,m+1)})
    pi={};d={}
    for z,l in Z.items():
        s=T(z);c=1
        while s not in Z: s=T(s);c+=1
        pi[l]=Z[s];d[l]=c
    seen=set()
    for l in pi:
        if l in seen: continue
        o=[];q=l
        while q not in seen: seen.add(q);o.append(q);q=pi[q]
        print(n,' '.join(o),'len',sum(d[a] for a in o))
for n in range(5,10): run(n)
