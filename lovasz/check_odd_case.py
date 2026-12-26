# both |bc|,|ac| odd, |G|=0 mod 4: forest plus further hexagons; does some switch set give one cycle?
import random,time,os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"check_accounting.py")).read().split("random.seed(5)")[0];exec(src)
random.seed(8);res={};seen={};T0=time.time()
def od(p):
    k=1;x=p
    while x!=tuple(range(len(p))):x=mul(x,p);k+=1
    return k
def cycles(nb,hx,on):
    N=len(nb);vis=[0]*N;c=0
    for i in range(N):
        if not vis[i]:
            c+=1;x=i
            while not vis[x]:
                vis[x]=1;x=nb[x][0 if on[hx[x]] else 1];vis[x]=1;x=nb[x][2]
    return c
while time.time()-T0<55:
    n=random.choice((5,6,7,8,9))
    def ri():
        p=list(range(n));q=p[:];random.shuffle(q)
        for i in range(random.randint(1,n//2)):p[q[2*i]],p[q[2*i+1]]=q[2*i+1],q[2*i]
        return tuple(p)
    a,b,c=ri(),ri(),ri()
    if od(mul(a,b))!=3 or c in(a,b):continue
    m,l=od(mul(b,c)),od(mul(a,c))
    if m%2==0 or l%2==0:continue
    nb=grp((a,b,c),1500)
    if nb is None or len(nb)%4 or len(nb)<=2*m:continue
    N=len(nb);side=[-1]*N;side[0]=0;q=[0];bip=True
    for x in q:
        for y in nb[x]:
            if side[y]<0:side[y]=1-side[x];q.append(y)
            elif side[y]==side[x]:bip=False
    if seen.get((N,m,l,bip),0)>=2:continue
    seen[N,m,l,bip]=seen.get((N,m,l,bip),0)+1
    hx=[-1]*N;h=0
    for i in range(N):
        if hx[i]<0:
            x=i
            for _ in range(3):hx[x]=h;x=nb[x][1];hx[x]=h;x=nb[x][0]
            h+=1
    on=[0]*h;cur=cycles(nb,hx,on);best=cur
    for it in range(6000):
        e=random.randrange(h);on[e]^=1;k=cycles(nb,hx,on)
        if k<=cur or random.random()<.02:cur=k
        else:on[e]^=1
        best=min(best,cur)
        if best==1 or (bip and best==2):break
        if time.time()-T0>58:break
    res.setdefault((bip,best),[]).append((N,m,l))
for k in sorted(res):print('bipartite' if k[0] else 'not bipartite','fewest cycles',k[1],'groups',len(res[k]),res[k][:12])
