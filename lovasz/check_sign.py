# Section 6 of TWO_GENERATORS.md, Theorem 3, for symmetric groups.
# pairs in S_n, |a|=4, b odd, generating S_n: how often does the explicit subgroup equal A_n?
import random,math,sys
random.seed(3)
def mul(p,q): return tuple(q[i] for i in p)
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def order(p):
    k=1;s=set();l=1
    for i in range(len(p)):
        if i in s: continue
        c=0
        while i not in s: s.add(i);i=p[i];c+=1
        l=l*c//math.gcd(l,c)
    return l
def odd(p): return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2
def size(gs,lim):
    e=tuple(range(len(gs[0])));S={e};st=[e]
    while st:
        g=st.pop()
        for h in gs:
            x=mul(g,h)
            if x not in S: S.add(x);st.append(x)
    return len(S)
for n,T in ((5,400),(6,300),(7,120)):
    N=math.factorial(n);t=[0,0];w=[0,0]
    while sum(t)<T:
        a=tuple(random.sample(range(n),n));b=tuple(random.sample(range(n),n))
        if order(a)!=4 or not odd(b) or order(b)<4 or size([a,b],0)!=N: continue
        o=odd(a);t[o]+=1
        ok=False
        for c in (b,inv(b)):
            if size([mul(a,a),mul(c,a)] if o else [a,mul(mul(c,a),inv(c))],0)==N//2: ok=True
        w[o]+=ok
    print(n,"a even: %d of %d; a odd: %d of %d"%(w[0],t[0],w[1],t[1]),flush=True)
