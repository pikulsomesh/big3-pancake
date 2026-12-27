# Coset enumeration (Todd-Coxeter) for the four relations in Theorem 4 of ANY_HEXAGONS.md.
# Usage: python3 tc.py     Prints the index of <b,c> in <a,b,c | a^2, b^2, c^2, (ab)^3, relation>, then with (bc)^m added, m = 3..12.
# "free m" is the bound used in the proof. The first line is a check on S4 (expected 6).
import sys
def tc(rels,sub,maxn):
    # involutive generators 0,1,2 ; HLT with coincidence
    t=[[None]*3];p=[0]
    def find(x):
        while p[x]!=x:p[x]=p[p[x]];x=p[x]
        return x
    q=[]
    def setv(x,g,y):
        x=find(x);y=find(y)
        for u,w in((x,y),(y,x)):
            if t[u][g] is None:t[u][g]=w
            elif find(t[u][g])!=find(w):q.append((t[u][g],w))
        proc()
    def proc():
        while q:
            x,y=q.pop();x=find(x);y=find(y)
            if x==y:continue
            if x>y:x,y=y,x
            p[y]=x
            for g in range(3):
                z=t[y][g]
                if z is None:continue
                z=find(z)
                if t[x][g] is None:t[x][g]=z
                elif find(t[x][g])!=z:q.append((t[x][g],z))
                if t[z][g] is None:t[z][g]=x
                elif find(t[z][g])!=x:q.append((t[z][g],x))
    def scan(x,w,define):
        while True:
            x=find(x);i=0;f=x
            while i<len(w) and t[f][w[i]] is not None:f=find(t[f][w[i]]);i+=1
            if i==len(w):
                if f!=x:q.append((f,x));proc()
                return
            j=len(w);b=x
            while j>i+1 and t[b][w[j-1]] is not None:b=find(t[b][w[j-1]]);j-=1
            if j==i+1:setv(f,w[i],b);return
            if not define:return
            t.append([None]*3);p.append(len(t)-1);n=len(t)-1
            setv(f,w[i],n)
    R=[["abc".index(c) for c in r] for r in rels]
    for s in sub:scan(0,["abc".index(c) for c in s],True)
    x=0
    while x<len(t):
        if find(x)==x:
            for r in R:
                if find(x)==x:scan(x,r,True)
            for g in range(3):
                if find(x)==x and t[x][g] is None:t.append([None]*3);p.append(len(t)-1);setv(x,g,len(t)-1)
        x+=1
        if x%200==0 and sum(p[i]==i for i in range(len(t)))>maxn:return None
    # verify
    return sum(p[i]==i for i in range(len(t)))
print("check S4xZ? ",tc(["ababab","acac","bcbcbcbc"],["b","c"],1000),"expect 6")
for n,r in [("L1","abcbac"),("L2","abcacbac"),("rho","abcabacbac"),("rhoc","abcacacbac")]:
    print(n,"free m, index of <b,c>:",tc(["ababab",r],["b","c"],20000),flush=True)
    for m in range(3,13):
        x=tc(["ababab",r,"bc"*m],["b","c"],8000);print("   m",m,"v",x,flush=True)
