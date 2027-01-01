# Lemma G and item 10 in random permutation groups with a parity coordinate (so X is bipartite). Local geometry only.
import random,sys,time
random.seed(int(sys.argv[1])); end=time.time()+float(sys.argv[2])
PR=set(range(5,100,2)); PRI={5,7,11,13,17,19,23,29,31,37}
def mono():
    k=random.choice([3,5,7,9,11,13,15]); bl=random.choice([3,4,5,6]); n=k*bl
    def one():
        l=list(range(bl)); random.shuffle(l); pi=list(range(bl)); q=random.randint(0,bl//2)
        for i in range(q): pi[l[2*i]],pi[l[2*i+1]]=l[2*i+1],l[2*i]
        p=list(range(n+2)); p[n],p[n+1]=n+1,n
        for i in range(bl):
            j=pi[i]; s=random.choice([1,-1]); t=random.randrange(k)
            if j==i:
                if s<0:
                    for x in range(k): p[i*k+x]=i*k+(t-x)%k
            elif j>i:
                for x in range(k): y=(s*x+t)%k; p[i*k+x]=j*k+y; p[j*k+y]=i*k+x
        return tuple(p)
    while 1:
        a,b=one(),one(); w=mul(b,a); I=tuple(range(n+2))
        if w!=I and mul(w,mul(w,w))==I: return n,I,a,b,w,one

st=dict(groups=0,pure=0,mixed=0,multi=0); mx=[]; bounds=[0,0]
def inv(n,fix):
    l=list(range(n)); random.shuffle(l); p=list(range(n+2)); p[n],p[n+1]=n+1,n
    for i in range(0,n-fix-1,2): p[l[i]],p[l[i+1]]=l[i+1],l[i]
    return tuple(p)
def mul(A,B): return tuple([A[i] for i in B])
while time.time()<end:
    n,I,a,b,w,one=mono()
    for _ in range(40):
        c=one(); r=mul(c,b); R=[I]; x=r
        while x!=I and len(R)<110: R.append(x); x=mul(x,r)
        m=len(R)
        if m not in PR: continue
        D=set(R)|{mul(x,b) for x in R}
        if sum(mul(a,mul(x,a)) in D for x in D)>1: continue
        ca=mul(c,a)
        if mul(ca,mul(ca,ca))==I: continue
        st['groups']+=1; W={1:w,-1:mul(w,w)}; idx={x:i for i,x in enumerate(R)}
        def word(*q):
            Z=I
            for t in q: Z=mul(Z,t)
            return Z
        P=[j for j in range(1,m) if word(R[j],w,R[j],w,R[j],w)==I]
        Ms={}
        for d in(1,-1):
            Ms[d]={}
            for x in range(1,m):
                Y=word(W[d],R[x],W[-d],R[x],W[d])
                if idx.get(Y,0): Ms[d][x]=(-idx[Y])%m
        for S in(P,Ms[1],Ms[-1]): assert m not in PRI or len(S)*(len(S)-1)<=m-1
        bounds=[max(bounds[0],len(P)),max(bounds[1],len(Ms[1]))]
        if Ms[1] or Ms[-1]:
            x,d=min((x,d) for d in Ms for x in Ms[d]); al=(x,x,Ms[d][x]); sg=(-d,d,d); kind='mixed'
        elif P: x=min(m-q for q in P); al=(x,)*3; sg=(-1,)*3; kind='pure'
        else: continue
        st[kind]+=1; g=I; pos=[]
        for k in range(3): pos.append(g); g=word(g,R[al[k]],W[sg[k]])
        assert g==I
        pt=lambda g:min(mul(g,x) for x in D)
        inc={}; par={}
        def f(z):
            while par[z]!=z: z=par[z]
            return z
        for k in range(3):
            for j in range(1,al[k]):
                h=mul(pos[k],R[j]); u,v=pt(mul(h,W[1])),pt(mul(h,W[-1]))
                for z in(u,v): inc.setdefault(z,[]).append((k,j)); par.setdefault(z,z)
                u,v=f(u),f(v); assert u!=v,'ring'; par[u]=v
        g0=0
        for z,L in inc.items():
            g0+=len(L)-1; D_={k:j for k,j in L}; assert len(D_)==len(L)
            for i in range(3):          # the three cases of the proof
                i2=(i+1)%3
                if i in D_ and i2 in D_:
                    al_j=al[i]-D_[i]; k_=D_[i2]; e=sg[i]
                    pv=(al_j==k_) and (k_ if e==1 else m-k_) in P
                    if i==0: assert kind=='mixed' and pv,'i=1'
                    if i and not pv: st['mx%d'%(i+1)]=st.get('mx%d'%(i+1),0)+1
                    if i==0: pass
                    elif i==1: assert pv or Ms[sg[1]].get(k_)==al_j,'i=2'
                    else: assert pv or Ms[sg[1]].get(al_j)==k_,'i=3'
        assert g0<=2*(x-1) and g0<=3*len(P)+2*len(Ms[1])
        if kind=='pure': assert g0==0
        else: mx.append((m,x,al[2],g0,len(P),len(Ms[1])))
        st['multi']+=g0>0
from collections import Counter
print('with m prime:',sum(1 for t in mx if t[0] in PRI),'both cases i=2,3 mixed:',st.get('mx2'),st.get('mx3'));print(st,'max |P|,|M|',bounds); print('mixed (m,x,y,g0,|P|,|M|):',Counter(mx).most_common(30))
