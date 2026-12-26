# Coset enumeration for the short relations of SHORT_RELATIONS.md, section 2. usage: python3 check_short_relations.py
def tc(rels,gens,mx=200000,sub=()):
    # gens are involutions a,b,c ; HLT coset enumeration
    T={g:[None] for g in gens};p=[0]
    def f(x):
        while p[x]!=x:p[x]=p[p[x]];x=p[x]
        return x
    def new(x,g):
        y=len(p);p.append(y)
        for h in gens:T[h].append(None)
        T[g][x]=y;T[g][y]=x;return y
    def merge(x,y):
        q=[(x,y)]
        while q:
            x,y=q.pop();x=f(x);y=f(y)
            if x==y:continue
            if x>y:x,y=y,x
            p[y]=x
            for g in gens:
                z=T[g][y]
                if z is None:continue
                T[g][y]=None
                if T[g][z]==y:T[g][z]=None
                x1=f(x);z1=f(z)
                if T[g][x1] is not None:q.append((T[g][x1],z1))
                elif T[g][z1] is not None:q.append((T[g][z1],x1))
                else:T[g][x1]=z1;T[g][z1]=x1
    def scan(x,w):
        x=f(x);
        while True:
            x=f(x);l=x;i=0
            while i<len(w) and T[w[i]][l] is not None:l=f(T[w[i]][l]);i+=1
            if i==len(w):
                if l!=x:merge(l,x)
                return
            r=x;j=len(w)
            while j>i and T[w[j-1]][r] is not None:r=f(T[w[j-1]][r]);j-=1
            if j==i:merge(l,r);return
            if j==i+1:
                T[w[i]][l]=r;T[w[i]][r]=l
                return
            new(l,w[i])
    for w in sub:scan(0,w)
    x=0
    while x<len(p):
        if len(p)>mx:return None
        if f(x)==x:
            for w in rels:
                if f(x)!=x:break
                scan(x,w)
            if f(x)==x:
                for g in gens:
                    if T[g][x] is None:new(x,g)
        x+=1
    live=[x for x in range(len(p)) if f(x)==x]
    return len(live),{g:{x:f(T[g][x]) for x in live} for g in gens}
def order(tab,w):
    x=0;k=0
    # regular rep if sub trivial
    while True:
        for g in w:x=tab[g][x]
        k+=1
        if x==0:return k
if __name__=="__main__":
    base=["ababab"]
    I=lambda w:w[::-1]
    S={"T1 c ab c aba c ab":["cabcabacab"],"T2 c ab c aba c ba":["cabcabacba"],
       "T1' c ba c aba c ba":["cbacabacba"],"T2' c ba c aba c ab":["cbacabacab"],
       "cac=b":["cacb"],"cac=aba":["cacaba"],"cbc=aba":["cbcaba"],"cbc=a":["cbca"]}
    for n,r in S.items():
        R=tc(base+r,"abc",60000)
        if R:print(n,R[0],"ab",order(R[1],"ab"),"ac",order(R[1],"ac"),"bc",order(R[1],"bc"),"abac",order(R[1],"abac"))
        else:print(n,"not finished")
