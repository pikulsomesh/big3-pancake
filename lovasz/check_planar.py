# NO_SHORT_RELATIONS.md: checks in the tiling of the hyperbolic plane by triangles and l-gons, m of each at every vertex.
# 1. The points of the infinite loop (abac)^oo are distinct, no triangle except the ring triangles has two of them, condition (F).
# 2. For random finite connected sets B of points off the loop, at least m triangles meet B and the other points off the loop.
import numpy as np, random, sys
from math import cos, pi
def run(m,l,seed,trials,size):
    R=random.Random(seed);G=np.array([[1,-.5,-cos(pi/l)],[-.5,1,-cos(pi/m)],[-cos(pi/l),-cos(pi/m),1]])
    s=[]
    for i in range(3):
        M=np.eye(3);M[i]-=2*G[i];s.append(M)
    a,b,c=s;I=np.eye(3);P=np.linalg.inv(G)[:,0]            # the point fixed by b and c
    inv=np.linalg.inv
    # key relative to the base point: coordinates of g P (rounded)
    key=lambda g:tuple(np.round(g@P,4)+0.0)
    rot=[I]
    for i in range(m-1):rot.append(rot[-1]@b@c)
    lr=[I]
    for i in range(l-1):lr.append(lr[-1]@a@c)
    rep={}
    def pt(g):
        k=key(g);rep.setdefault(k,g);return k
    def triangles(k):
        g=rep[k];return [frozenset((k,pt(g@r@a),pt(g@r@b@a))) for r in rot]
    def lgons(k):
        g=rep[k];return [frozenset(pt(g@r@x) for x in lr) for r in rot]
    t=a@b@a@c;ti=inv(t);n=5;T={0:I}
    for i in range(1,n+3):T[i]=T[i-1]@t;T[-i]=T[1-i]@ti
    Z=set();core=[]
    for i in range(-n-2,n+3):
        x,y=pt(T[i]),pt(T[i]@a);Z|={x,y}
        if abs(i)<=2:core+=[x,y]
    assert len(Z)==2*(2*n+5)
    ring={frozenset((pt(T[i]),pt(T[i]@a),pt(T[i+1]))) for i in range(-n-2,n+2)}
    for k in core:
        for q in triangles(k):
            assert len(q)==3 and (len(q&Z)==1 or q in ring)
        for q in lgons(k):
            z=q&Z;assert len(q)==l and len(z)<=3
            if len(z)==3:
                assert any(z=={pt(T[i-1]@a),pt(T[i]),pt(T[i]@a)} for i in range(-n,n+1))
            if len(z)==2:assert any(z=={pt(T[i]),pt(T[i+1])} for i in range(-n,n+1))
    worst={}
    for _ in range(trials):
        # start next to the loop, grow by neighbours, preferring points with many neighbours already in B or on the loop
        k=R.choice(core);B={R.choice([p for q in triangles(k) for p in q if p not in Z])};N=R.randint(1,size)
        while True:
            f=sum(1 for q in {q for p in B for q in triangles(p)} if q-Z-B)
            nn=len(B);worst[nn]=min(worst.get(nn,10**9),f)
            if nn>=N:break
            cand={p for x in B for q in triangles(x) for p in q}-B-Z
            cand=R.sample(sorted(cand),min(6,len(cand)))
            if R.random()<.8:cand.sort(key=lambda p:-sum(1 for q in triangles(p) if len(q&(B|Z))>=2)-R.random()/2)
            B.add(cand[0])
    ok=all(f>=m for f in worst.values())
    bd=all(f>=(m-1.5)*n1-2.25*(n1-1)/(l-1.5)+1.5-m*n1/4-1e-9 for n1,f in worst.items() if n1>1)
    print(f'm={m} l={l}: loop ok; least f by size',dict(sorted(worst.items())),'all >= m:',ok,'bound of the lemma:',bd)
if __name__=='__main__':
    m,l,seed,tr,size=map(int,sys.argv[1:]);run(m,l,seed,tr,size)
