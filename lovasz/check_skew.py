"""Counts in PGL(2, p) for Theorem 3 of STRAIGHT_FOUR.md. Usage: python3 check_skew.py p"""
import sys,itertools
from collections import Counter
def run(p):
    inv=[0]+[pow(x,-1,p) for x in range(1,p)]
    def N(m):
        m=[x%p for x in m];k=inv[next(x for x in m if x)]
        return tuple(x*k%p for x in m)
    def M(x,y): return N((x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3]))
    I=(1,0,0,1)
    invs={N((x,y,z,(-x)%p)) for x in range(p) for y in range(p) for z in range(p) if (x*x+y*z)%p}
    def o(x):
        y=x;k=1
        while y!=I: y=M(y,x);k+=1
        return k
    def skew(a,b,c):
        s=M(b,c);P=[I]
        while (q:=M(P[-1],s))!=I:P.append(q)
        R=[M(x,b) for x in P];D=set(P)|set(R)
        con=lambda x:M(M(a,x),a)
        for r in R:
            if r not in P and con(r) in D:
                t=M(r,b)
                if con(M(t,t)) not in D:return True
        return False
    def free(a,t,c):
        s=M(t,c);P=[I]
        while (q:=M(P[-1],s))!=I:P.append(q)
        D=set(P)|{M(x,t) for x in P}
        return all(M(M(a,x),a) not in D for x in D if x!=I)
    L=sorted(invs);sq={x*x%p for x in range(1,p)}
    res=Counter();ex={}
    for ch in (0,1):
        # a,b product order 3: same class
        cl=[x for x in L if ((x[0]*x[3]-x[1]*x[2])%p in sq)==bool(ch)]
        if not cl: continue
        a=cl[0];b=next((x for x in cl if x!=a and o(M(a,x))==3),None)
        if b is None: continue
        for c in L:
            if c in(a,b):continue
            G={I};F=[I]
            m=o(M(b,c))
            if m%2 or m==2: continue
            if not skew(a,b,c): continue
            n=o(M(a,c));t=M(M(a,b),a);k=o(M(t,c))
            c2=n%2==1 or skew(b,a,c)
            if t==c: continue
            c3=(k%2==1 and k<=25) or not free(a,t,c)
            # size
            while F:
                x=F.pop()
                for g in(a,b,c):
                    y=M(x,g)
                    if y not in G:G.add(y);F.append(y)
            key=(c2,c3);res[key]+=1
            if len(ex.setdefault(key,set()))<4: ex[key].add((len(G),n,m,k))
    print(p,dict(res),ex.get((True,True)),flush=True)
run(int(sys.argv[1]))
