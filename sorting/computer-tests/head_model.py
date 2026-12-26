import random
def run(n,start,w):
    # lifted head model; tokens at cells 0..n-1 ; crossing counts
    pos={start[i]:i for i in range(n)}; h=0; m=dict.fromkeys(start,0); t=0; raw=dict.fromkeys(start,0)
    for f in w:
        d=-1 if t%2==0 else 1
        cr=[]
        for k in range(f):
            cell=h-1-k if d<0 else h+k
            x=[y for y in start if (pos[y]-cell)%n==0][0]; cr.append(x)
        for x in cr: m[x]-=d; raw[x]+=1
        if f==2: # first crossed moves in direction d
            pos[cr[0]]+=d; pos[cr[1]]-=d
        h+=d*f; t+=1
    s=[]
    for i in range(n):
        cell=h+i if t%2==0 else h-1-i
        s.append([y for y in start if (pos[y]-cell)%n==0][0])
    return s,pos,h,m,raw
for _ in range(20000):
    n=random.randint(4,8);st=random.sample(range(1,n+1),n);w=[random.randint(0,2) for _ in range(random.randint(0,25))]
    s=[(x,1) for x in st]
    for f in w: k=n-f; s=[(x,-g) for x,g in reversed(s[:k])]+s[k:]
    a,pos,h,m,raw=run(n,st,w); T=len(w)
    assert a==[x for x,_ in s]
    M=sum(m.values()); 
    assert h==-M,(h,M)
    for i,(x,g) in enumerate(s,1):
        assert (g<0)==((m[x]+T)%2==1)
        q= -M+i-1+n*m[x] if T%2==0 else -M-i+n*(m[x]+1)
        assert pos[x]==q,(T,pos[x],q)
print("model identity verified")
