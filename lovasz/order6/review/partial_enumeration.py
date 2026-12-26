# own partial Todd-Coxeter for involution generators: breadth-first tree + deduce/coincide, no hole filling except new neighbours
import sys
def run(rels,targets,lim):
    T=[[None]*3]; P=[0]
    def f(x):
        while P[x]!=x: x=P[x]
        return x
    def join(x,y):
        st=[(x,y)]
        while st:
            x,y=st.pop(); x=f(x); y=f(y)
            if x==y: continue
            if y<x: x,y=y,x
            P[y]=x
            for g in range(3):
                z=T[y][g]
                if z is not None:
                    z=f(z); w=T[x][g]
                    if w is None: T[x][g]=z
                    else: st.append((w,z))
                    if T[z][g] is None: T[z][g]=x
                    else: st.append((T[z][g],x))
    def go(x,w):
        for g in w:
            x=T[x][g]
            if x is None: return None
            x=f(x)
        return x
    rot=set()
    for r in rels:
        for q in (r,r[::-1]):
            for i in range(len(q)): rot.add(tuple(q[i:]+q[:i]))
    def scan(x):
        ch=False
        for r in rot:
            x=f(x); i=0; u=x; n=len(r)
            while i<n and T[u][r[i]] is not None: u=f(T[u][r[i]]); i+=1
            j=n; v=x
            while j>i and T[v][r[j-1]] is not None: v=f(T[v][r[j-1]]); j-=1
            if j==i:
                if u!=v: join(u,v); ch=True
            elif j==i+1:
                T[u][r[i]]=v
                if T[v][r[i]] is None: T[v][r[i]]=u
                elif f(T[v][r[i]])!=f(u): join(T[v][r[i]],u)
                ch=True
        return ch
    def hit():
        for l,r,name in targets:
            u=go(f(0),l); v=go(f(0),r)
            if u is not None and u==v: return name
    i=0; rounds=0; nxt=1000
    while i<len(T) and len(T)<lim:
        if f(i)==i:
            for g in range(3):
                if f(i)==i and T[i][g] is None:
                    T.append([None]*3); P.append(len(T)-1); n=len(T)-1; T[i][g]=n; T[n][g]=i
        i+=1
        if i>=nxt or i==len(T):
            nxt=int(i*1.6)+200
            ch=True
            while ch:
                ch=False
                for x in range(len(T)):
                    if P[x]==x and scan(x): ch=True
            h=hit()
            if h: return h
    return hit()
W=lambda s:['abc'.index(x) for x in s]
def dih(m): return [('bc'*k) for k in range(m)]+['bc'*k+'b' for k in range(m)]
def targets(l,m):
    t=[(W('ac'*j),[],'(ac)^%d=1'%j) for j in range(1,l)]+[(W('bc'*j),[],'(bc)^%d=1'%j) for j in range(1,m)]
    for y in dih(m)[1:]:
        for w in dih(m): t.append((W('a'+y+'a'),W(w),'a%sa=%s'%(y,w)))
    return t
import re
for line in open(sys.argv[1]):
    p=line.split(); l,m=int(p[2]),int(p[3]); s=' '.join(p[4:])
    def ex(s):   # expand GAP word; all generators are involutions, but powers of groups need care for inverses: (u)^-1 = reversed
        out='';i=0
        def parse(i):
            res=''
            while i<len(s) and s[i]!=')':
                if s[i]=='(':
                    sub,i=parse(i+1); i+=1
                else: sub=s[i]; i+=1
                mm=re.match(r'\^(-?\d+)',s[i:])
                if mm:
                    k=int(mm.group(1)); i+=len(mm.group(0)); sub=(sub if k>0 else sub[::-1])*abs(k)
                res+=sub
                if i<len(s) and s[i] in '*,': i+=1
            return res,i
        return parse(0)[0]
    rels=[ex(x) for x in s.split(';')]
    R=[W(x) for x in ['aa','bb','cc','ab'*3,'bc'*m,'ac'*l]+rels][3:]
    pass
    print(p[1],l,m,rels,'->',run(R,targets(l,m),25000),flush=True)
