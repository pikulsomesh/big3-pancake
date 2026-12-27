# check_groups.py l m: second program for section 10, no shared code with groups.cpp. For each group in in/lm/finite.in: own coset enumeration;
# quotients by normal closures are formed by congruence closure on the finished table (no new enumeration). Then the list of qualifying marked
# groups is compared with out/lm/cycles.txt, and every cycle is walked.
import sys,gzip
l,m=int(sys.argv[1]),int(sys.argv[2]);K=sys.argv[1]+sys.argv[2];MIN=2*m*(2*m+1)
def tc(rels,lim=20000000):
    t=[[-1]*3];p=[0]
    def fd(x):
        while p[x]!=x:p[x]=p[p[x]];x=p[x]
        return x
    def coin(x,y):
        q=[(x,y)]
        while q:
            x,y=q.pop();x=fd(x);y=fd(y)
            if x==y:continue
            if x>y:x,y=y,x
            p[y]=x
            for g in range(3):
                e=t[y][g]
                if e<0:continue
                t[y][g]=-1
                if t[e][g]==y:t[e][g]=-1
                u=fd(x);v=fd(e)
                if t[u][g]>=0:q.append((v,t[u][g]))
                elif t[v][g]>=0:q.append((u,t[v][g]))
                else:t[u][g]=v;t[v][g]=u
    c=0
    while c<len(t):
        for w in rels:
            if p[c]!=c:break
            f=b=c;i=0;j=len(w)-1
            while True:
                while i<=j and t[f][w[i]]>=0:f=t[f][w[i]];i+=1
                if i>j:
                    if f!=b:coin(f,b)
                    break
                while j>=i and t[b][w[j]]>=0:b=t[b][w[j]];j-=1
                if j<i:coin(f,b);break
                if i==j:t[f][w[i]]=b;t[b][w[i]]=f;break
                n=len(t);t.append([-1]*3);p.append(n);t[f][w[i]]=n;t[n][w[i]]=f
        if p[c]==c:
            for g in range(3):
                if t[c][g]<0:n=len(t);t.append([-1]*3);p.append(n);t[c][g]=n;t[n][g]=c
        c+=1
        if len(t)>lim:raise SystemExit('limit')
    k={x:i for i,x in enumerate(x for x in range(len(t)) if p[x]==x)}
    return norm([[k[fd(t[x][g])] for g in range(3)] for x in k])
def norm(t):                     # relabel by breadth-first search from 1: two marked groups are equal exactly if these tables are equal
    ix={0:0};q=[0]
    for x in q:
        for y in t[x]:
            if y not in ix:ix[y]=len(q);q.append(y)
    return tuple(tuple(ix[y] for y in t[x]) for x in q)
W=lambda s:['abc'.index(c) for c in s]
def go(t,w,x=0):
    for g in w:x=t[x][g]
    return x
Dw=[W('bc'*k+b) for k in range(m) for b in('','b')]
def qual(t):
    if len(t)<MIN or any(go(t,W('ac')*j)==0 for j in range(1,l)) or any(go(t,W('bc')*j)==0 for j in range(1,m)):return False
    par=[None]*len(t);par[0]=0
    for x in range(len(t)):      # BFS order
        for y in t[x]:
            if par[y] is None:par[y]=1-par[x]
            elif par[y]==par[x]:return False
    d={go(t,y) for y in Dw};return not any(go(t,[0]+y+[0]) in d for y in Dw[1:])
def words(t):
    w=[None]*len(t);w[0]=[]
    for x in range(len(t)):
        for g in range(3):
            if w[t[x][g]] is None:w[t[x][g]]=w[x]+[g]
    return w
def quotient(t,cl):              # all elements of cl become 1
    p=list(range(len(t)));q=[(0,x) for x in cl]
    def fd(x):
        while p[x]!=x:p[x]=p[p[x]];x=p[x]
        return x
    while q:
        x,y=q.pop();x=fd(x);y=fd(y)
        if x==y:continue
        p[max(x,y)]=min(x,y);
        for g in range(3):q.append((t[x][g],t[y][g]))
    r=[x for x in range(len(t)) if p[x]==x];ix={x:i for i,x in enumerate(r)}
    return norm([[ix[fd(t[x][g])] for g in range(3)] for x in r])
found={}
def rec(t,nm):
    if not qual(t) or t in found:return
    found[t]=nm;w=words(t);N=len(t);done=[False]*N;done[0]=True;gen=[t[0][g] for g in range(3)]
    for x in range(1,N):
        if done[x]:continue
        c=[x];done[x]=True;big=False
        for y in c:
            for g in range(3):
                z=t[go(t,w[y],gen[g])][g]
                if not done[z]:done[z]=True;c.append(z)
        if (len(c)+1)*MIN>N:continue     # the kernel contains the class and 1, and a quotient has at least 2m(2m+1) elements
        rec(quotient(t,c),nm+' / '+''.join('abc'[g] for g in w[x]))
B=[W('ab'*3),W('ac'*l),W('bc'*m)]
for ln in open(f'in/{K}/finite.in'):
    nm,r=ln.strip().split('|');rec(tc(B+[W(x) for x in r.split(';')]),nm)
print(K,len(found),'qualifying marked groups found, orders',sorted(len(t) for t in found))
X=gzip.open(f'out/{K}/cycles.txt.gz','rt').read().split('\n');ok=0;S=set()
for i in range(0,len(X)-3,4):
    nm,r,N,h=X[i:i+4];t=tc(B+[W(x) for x in r.split(';')]);x=0;seen=set()
    for ch in h:seen.add(x);x=t[x]['abc'.index(ch)]
    good=x==0 and len(seen)==len(h)==len(t)==int(N) and t in found;ok+=good;S.add(t)
    if not good:print('BAD',nm)
print(ok,'Hamilton cycles walked and correct;','the two lists of groups are',"equal" if S==set(found) else "DIFFERENT")
