import random,time,itertools,sys
from collections import Counter,deque
random.seed(int(sys.argv[1]));TL=float(sys.argv[2])
# GF(2^16)
EX=[0]*131072;LG=[0]*65536;x=1
for i in range(65535):
    EX[i]=EX[i+65535]=x;LG[x]=i;x<<=1
    if x>>16:x^=0x1100B
def corank(M):
    n=len(M);M=[r[:] for r in M];r=0
    for c in range(n):
        p=next((i for i in range(r,n) if M[i][c]),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];L=LG[M[r][c]];nz=[(j,LG[v]) for j,v in enumerate(M[r]) if v]
        for i in range(r+1,n):
            if M[i][c]:
                f=(LG[M[i][c]]-L)%65535;R=M[i]
                for j,l in nz:R[j]^=EX[f+l]
        r+=1
    return n-r
def table(g,lim):
    n=len(g[0]);I=tuple(range(n));ix={I:0};el=[I];R=[[],[],[]]
    for u in el:
        if len(el)>lim:return None
        for s in range(3):
            w=tuple(u[i] for i in g[s])
            if w not in ix:ix[w]=len(el);el.append(w)
            R[s].append(ix[w])
    return R
class Gp:
    def __init__(s,R):
        s.R=R;N=s.N=len(R[0]);s.sg=[-1]*N;s.sg[0]=0;q=[0];s.bip=True
        for u in q:
            for t in R:
                if s.sg[t[u]]<0:s.sg[t[u]]=1-s.sg[u];q.append(t[u])
                elif s.sg[t[u]]==s.sg[u]:s.bip=False
        s.pt=[-1]*N;v=0
        for g in range(N):
            if s.pt[g]<0:
                u=g
                while s.pt[u]<0:s.pt[u]=s.pt[R[1][u]]=v;u=R[2][R[1][u]]
                v+=1
        s.v=v;s.m=N//v//2;s.hx=[];s.hid=[-1]*N
        for g in range(N):
            if s.hid[g]<0 and s.sg[g]==0:
                h=[g]
                for i in range(5):h.append(R[(1,0)[i%2]][h[-1]])   # g,gb,gba,...
                for y in h:s.hid[y]=len(s.hx)
                s.hx.append(h)
    def loop(s,w):  # vertices; None if repeated
        u=0;V=[];
        for y in w:h=s.R[0][u];V.append((h,y));u=s.R[y][h];V.append((u,y))
        if u or len({a for a,_ in V})<len(V):return None
        return V
    def cycles(s,col):
        seen=[0]*s.N;C=[]
        for g in range(s.N):
            if seen[g]:continue
            c=[];x=g;l=-1
            while not seen[x]:
                seen[x]=1;c.append(x);l=next(t for t in(0,1,2) if t!=col[x] and t!=l);x=s.R[l][x]
            C.append(c)
        return C
def analyse(G,w,exh):
    V=G.loop(w);col=[0]*G.N;on=set()
    for x,y in V:col[x]=y;on.add(x)
    H=[h for h in G.hx if not any(x in on for x in h)];C=G.cycles(col);k=len(C)
    # b-edges: position and direction on concatenated circle
    pos={};cy={};p=0;bands=[]
    for i,c in enumerate(C):
        p+=1;st=p
        for x in c:p+=1;pos[x]=p;cy[x]=i
        p+=1
        if i:bands.append((st,p,0))
    na=len(bands);bdir={}
    for i,c in enumerate(C):
        for j,x in enumerate(c):
            y=c[(j+1)%len(c)]
            if G.R[1][x]==y and col[x]==0 and not(len(c)==2):bdir[min(x,y)]=(x,y,j==len(c)-1)
    def d(x):  # +1 if edge x,xb runs from even x to odd
        a,b,_=bdir[min(x,G.R[1][x])];return 1 if G.sg[a]==0 else -1
    # endpoints: shrink ends to vertex positions; edge crossing the seam -> rotate cycles so no b-edge is at the seam
    for h in H:
        e=[(h[0],h[1]),(h[2],h[3]),(h[4],h[5])]
        # middle edge: near half at h[2], far half at h[3]; bands ends as points
        bands.append((pos[h[0]],pos[h[2]],int(d(h[0])!=d(h[2]))))
        bands.append((pos[h[3]],pos[h[4]],int(d(h[2])!=d(h[4]))))
    n=len(bands);A=[[0]*n for _ in range(n)]
    for i in range(n):
        a,b,t=bands[i];a,b=min(a,b),max(a,b);A[i][i]=t
        for j in range(i):
            A[i][j]=A[j][i]=int((a<bands[j][0]<b)!=(a<bands[j][1]<b))
    # connectivity, consistency
    par=list(range(k))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for h in H:
        for x in(h[2],h[4]):par[f(cy[x])]=f(cy[h[0]])
    conn=len({f(i) for i in range(k)})==1
    adj=[[] for _ in range(k)]
    cons=True
    for h in H:
        for x,y in((h[0],h[2]),(h[2],h[4])):
            s=d(x)*d(y);adj[cy[x]].append((cy[y],s));adj[cy[y]].append((cy[x],s))
    sg=[0]*k
    for i in range(k):
        if sg[i]:continue
        sg[i]=1;q=[i]
        for u in q:
            for t,s in adj[u]:
                if not sg[t]:sg[t]=sg[u]*s;q.append(t)
                elif sg[t]!=sg[u]*s:cons=False
    # theorem 1 count formula on random H
    ok1=True
    for _ in range(3):
        S=[i for i in range(len(H)) if random.random()<.5];c2=col[:]
        for i in S:
            for x in H[i]:c2[x]=1
        I=list(range(na))+[na+2*i+t for i in S for t in(0,1)]
        ok1&=len(G.cycles(c2))==1+corank([[A[i][j] for j in I] for i in I])
    B=[r[:] for r in A]
    for i in range(len(H)):
        y=random.randrange(1,65536);B[na+2*i][na+2*i+1]^=y;B[na+2*i+1][na+2*i]^=y
    cr=corank(B)
    # theorem 2 for every C
    def thm2(ci):
        P=[i for i in range(k) if i!=ci];pp=list(range(len(H)+k))
        def f(x):
            while pp[x]!=x:x=pp[x]
            return x
        for i,h in enumerate(H):
            for x in(h[0],h[2],h[4]):
                if cy[x]!=ci:pp[f(len(H)+cy[x])]=f(i)
        ends={}
        for i,h in enumerate(H):
            for x in(h[0],h[2],h[4]):
                if cy[x]==ci:ends.setdefault(f(i),[]).append(pos[x])
        comps={f(i) for i in range(len(H))}|{f(len(H)+c) for c in P};cl={c:c for c in comps}
        def g(x):
            while cl[x]!=x:x=cl[x]
            return x
        L=[c for c in comps if c in ends]
        for a,b in itertools.combinations(L,2):
            if g(a)==g(b):continue
            sq=sorted([(q,0) for q in ends[a]]+[(q,1) for q in ends[b]]);ch=sum(sq[i][1]!=sq[i-1][1] for i in range(len(sq)))
            if ch>=4:cl[g(a)]=g(b)
        D={}
        for c in comps:D.setdefault(g(c),[]).append(c)
        bad=0
        for r in D:
            cyc=[c for c in P if g(f(len(H)+c))==r]
            if not cyc:continue
            hs=[h for i,h in enumerate(H) if g(f(i))==r]
            if not any(cy[x]==ci for h in hs for x in(h[0],h[2],h[4])):bad+=1;continue
            if len(cyc)%2:
                ad={}
                for h in hs:
                    for x,y in((h[0],h[2]),(h[2],h[4])):
                        s=d(x)*d(y);ad.setdefault(cy[x],[]).append((cy[y],s));ad.setdefault(cy[y],[]).append((cy[x],s))
                sg={};co=True
                for i in ad:
                    if i in sg:continue
                    sg[i]=1;q=[i]
                    for u in q:
                        for t,s in ad[u]:
                            if t not in sg:sg[t]=sg[u]*s;q.append(t)
                            elif sg[t]!=sg[u]*s:co=False
                bad+=co
        return bad
    t2=max(thm2(i) for i in range(k))
    ex=None
    if exh and len(H)<=9:
        ex=False
        for S in itertools.product((0,1),repeat=len(H)):
            c2=col[:]
            for i,h in enumerate(H):
                if S[i]:
                    for x in h:c2[x]=1
            if len(G.cycles(c2))==1:ex=True;break
    return dict(k=k,H=len(H),conn=conn,cons=cons,ok1=ok1,cr=cr,t2=t2,ex=ex)
def P(s):return [int(i) for i in s.split(',')]
if TL==0:
    for g,w in(((P('3,8,7,0,4,5,6,2,1'),P('3,8,6,0,4,5,2,7,1'),P('3,1,8,0,4,7,6,5,2')),'cccbccccbcccbbccccbbcccbc'),
      ((P('4,5,7,6,0,1,3,2,9,8'),P('6,5,4,7,2,1,0,3,9,8'),P('7,5,9,8,6,1,4,0,3,2')),'cbcccbccbcccbcbcccbccbcccb')):
        G=Gp(table(g,2000));print(G.N,G.m,G.v,len(w),[analyse(G,[1+(c=='c') for c in w],False) for _ in range(2)],flush=True)
    sys.exit()
st=Counter();t0=time.time();kinds=set()
def inv(n):
    p=list(range(n));l=random.sample(range(n),n)
    for i in range(random.randint(1,n//2)):p[l[2*i]],p[l[2*i+1]]=l[2*i+1],l[2*i]
    return p
while time.time()-t0<TL:
    n=random.randint(5,10);g=[inv(n) for _ in 'abc'];a,b,c=g;x=list(range(n))
    for _ in range(3):x=[b[a[i]] for i in x]
    if a==b or b==c or a==c or x!=list(range(n)):continue
    if random.random()<.6:g=[p+[n+1,n] for p in g]
    R=table(g,2000)
    if not R:continue
    G=Gp(R)
    if not G.bip or G.pt[0]==G.pt[R[0][0]] or G.v<4:continue
    kinds.add((G.N,G.m,G.v))
    # shortest two-letter loops
    dist=[99]*G.N;dist[0]=0;q=deque([0])
    while q:
        u=q.popleft()
        for s in(1,2):
            y=R[0][R[s][u]]
            if dist[y]==99:dist[y]=dist[u]+1;q.append(y)
    found=[];tt=time.time()
    def go(u,on,w,L):
        if len(found)>=12 or time.time()-tt>3:return
        for s in random.sample((1,2),2):
            h=R[s][R[0][u]]
            if len(w)+1==L:
                if h==0 and len(set(w+[s]))==2:found.append(w+[s])
            elif G.pt[h] not in on and dist[h]<=L-len(w)-1:go(h,on|{G.pt[h]},w+[s],L)
    for L in range(2,15):
        go(0,{G.pt[0]},[],L)
        if found or time.time()-tt>3:break
    if time.time()-tt>3:found=[]
    def facing(w):  # list of (z) with two consecutive facing hexagons at a point off W
        V=G.loop(w);S={G.pt[x] for x,_ in V};E={(V[(2*i-1)%len(V)][0],V[2*i][0]) for i in range(len(w))}
        E={(R[0][V[2*i][0]],V[2*i][0]) for i in range(len(w))}
        out=[];
        for z in range(G.N):
            if G.sg[z]==1 and G.pt[z] not in S:
                e1=(R[0][R[1][R[0][z]]],R[1][R[0][z]]);y=R[0][R[2][z]];e2=(R[1][y],R[0][R[1][y]])
                if e1 in E and e2 in E:out.append(z)
        return out,S
    for w in found:
        f_,S=facing(w);st['shortest',G.v>18,'pair' if f_ else 'none']+=1
    # other two-letter loops: Lemma 3
    for _ in range(40):
        u=0;w=[];on=[G.pt[0]];
        for _ in range(60):
            s=random.choice((1,2));h=R[s][R[0][u]]
            if h==0:w.append(s);break
            if G.pt[h] in on:w=None;break
            on.append(G.pt[h]);w.append(s);u=h
        else:w=None
        if not w or len(set(w))<2:continue
        f_,S=facing(w)
        Vs=[0];
        for s in w:Vs.append(R[s][R[0][Vs[-1]]])
        ent=[R[0][x] for x in Vs[:-1]]  # odd entry vertices, step i enters point via ent[i], letter w[i]
        for z in f_[:3]:
            i=ent.index(R[1][R[0][z]]);j=ent.index(R[0][R[1][R[0][R[2][z]]]]);r=len(w);L=(j-i)%r
            if L==1:st['lemma q=p']+=1;continue
            rest=[w[(j+t)%r] for t in range(r-L)]
            new=[1,2,1]+rest;u=R[0][ent[i]];pts=[]
            for s in new:u=R[s][R[0][u]];pts.append(G.pt[u])
            st['lemma3',u==R[0][ent[i]] and len(set(pts))==len(new)==r-L+3]+=1
    # random directed cycles, small groups exhaustive
    if G.N<=400:
        for _ in range(3):
            u=0;w=[];vis={0}
            for _ in range(80):
                o=[s for s in(1,2)]
                s=random.choice(o);h=R[s][R[0][u]]
                w.append(s);u=h
                if h==0:break
                if h in vis:w=None;break
                vis.add(h)
            if not w or u:continue
            if G.loop(w) is None:continue
            r=analyse(G,w,True);good=r['cr']==0
            st['thm1 count',r['ok1']]+=1
            if r['t2']:st['thm2 bad -> ext-good?',good]+=1
            if r['ex'] is not None:st['exhaustive vs det',r['ex']==good]+=1;st['exhaustive, thm2 bad' if r['t2'] else 'exhaustive, thm2 silent',r['ex']]+=1
            st['cr>=t2',r['cr']>=r['t2']]+=1
print(len(kinds),'kinds');[print(k,v) for k,v in sorted(st.items(),key=str)]
