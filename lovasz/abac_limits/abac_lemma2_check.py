import random,time
random.seed(5)
mul=lambda p,q:tuple(p[i] for i in q)   # (pq)(i)=p(q(i))
def order(p):
    e=tuple(range(len(p)));q=p;k=1
    while q!=e:q=mul(q,p);k+=1
    return k
def inv(n):
    L=list(range(n));random.shuffle(L);p=list(range(n))
    for i in range(random.randint(1,n//2)):x,y=L[2*i],L[2*i+1];p[x],p[y]=y,x
    return tuple(p)
def sgnhom(gens,e):  # bipartite test + closure
    col={e:0};st=[e]
    for g in st:
        for s in gens:
            h=mul(g,s)
            if h in col:
                if col[h]==col[g]:return None
            else:
                if len(col)>20000:return None
                col[h]=1-col[g];st.append(h)
    return col
odd={};ev={};t0=time.time();L4=0
while time.time()-t0<100:
    n=random.randint(6,14);a=inv(n);b=inv(n)
    if order(mul(a,b))!=3:continue
    c=inv(n);l=order(mul(a,c));m=order(mul(b,c))
    if l<3 or m<3:continue
    e=tuple(range(n));bc=mul(b,c);D=[];x=e
    for i in range(m):D+= [x,mul(x,b)];x=mul(x,bc)
    Ds=set(D)
    if a in Ds or any(d!=e and mul(a,mul(d,a)) in Ds for d in D):continue
    G=sgnhom((a,b,c),e)
    if G is None:continue
    t=mul(mul(a,b),mul(a,c));k=order(t);pts=set();x=e
    pt=lambda g:min(mul(g,d) for d in D)
    for i in range(k):pts.add(pt(x));pts.add(pt(mul(x,a)));x=mul(x,t)
    w=e
    for s in (a,c,a,b,a,c,a):w=mul(w,s)
    ok=len(pts)==2*k and (l%2==0 or (k>=3 and w not in Ds))
    (odd if l%2 else ev).setdefault((len(G),m,l,k),[]).append(ok)
print('l odd',len(odd),'bad',[k for k in odd if not all(odd[k])]);print('l even',len(ev),'not distinct',[k for k in ev if not all(ev[k])][:8])
