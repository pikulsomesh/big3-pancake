"""Tests Lemma 4 on real stacks. For random involutions c on the first k places, four units are built with real
flips, linked at random by other squares, and joined as check_joint.py says. Cycles are traced flip by flip."""
import random,sys
from check_joint import *
def run(k,rng):
    c=list(range(k)); p=rng.sample(range(k),k); r=rng.randrange(1,k//2+1)
    for i in range(r): c[p[2*i]],c[p[2*i+1]]=p[2*i+1],p[2*i]
    if rng.random()<.5: c=list(range(k))[::-1]
    n=10*k+3+rng.randrange(3)
    A=lambda s:s[::-1]
    B=lambda s:s[n-2::-1]+s[n-1:]
    C=lambda s:tuple(s[c[i]] for i in range(k))+s[k:]
    on=set()
    def switch(s):
        assert s not in on
        for _ in range(4): on.add(s); s=A(s); on.add(s); s=C(s)
        assert C(A(C(A(s))))==A(C(A(C(s))))
    rot=lambda s,g: s[g:]+s[:g]
    # places: region 1 = 0..2k-1, region 2 = 2k..4k-1, Q = 4k..6k-1, regions 3, 4 = 6k..8k-1, 8k..10k-1; gap = middle
    def flip(s,mid,side):       # flip the right (1) or left (0) block at the gap before place mid
        t=rot(s,mid); t=C(t) if side else A(C(A(t))); return rot(t,n-mid)
    def act(s,mid,bits):
        for side in (0,1):
            if bits[side]: s=flip(s,mid,side)
        return s
    base=tuple(rng.sample(range(n),n))
    circ=lambda a,u,f=(0,0),h=(0,0): act(act(act(act(act(base,k,u[:2]),3*k,u[2:]),5*k,a),7*k,f),9*k,h)
    def trace(s):
        seen=set(); o=s
        while 1:
            seen.add(s); s=B(s); seen.add(s); s=C(s) if s in on else A(s)
            if s==o: return seen
    # random links between the root circles: one group through region 3, one through region 4
    m=MEMBERS[:]; rng.shuffle(m); i=rng.randrange(0,4); g1=m[:i]; g2=m[i:i+rng.randrange(0,5-i)]
    f=(1,rng.randrange(2)); h=(1,rng.randrange(2))
    if len(g1)>1:
        for a in g1: switch(rot(circ(a,ROOT),7*k))
        switch(rot(circ((0,0),ROOT,f),5*k))
    if len(g2)>1:
        for a in g2: switch(rot(circ(a,ROOT),9*k))
        switch(rot(circ((0,0),ROOT,(0,0),h),5*k))
    ch0={a:0 for a in MEMBERS}
    def lay(ch,add):
        for a in MEMBERS:
            for d,l in PATTERNS[ch[a]][0]:
                s=rot(circ(a,l[0]),k if d==0 else 3*k)
                if add: switch(s)
                else:
                    for _ in range(4): on.remove(s); s=A(s); on.remove(s); s=C(s)
    lay(ch0,1)
    # read off the arrangement of the root circles' outer arcs
    start={}
    for a in MEMBERS: s=rot(circ(a,ROOT),5*k); start[s]=(a,0); start[A(s)]=(a,1)   # s leaves the gap to the left, by B
    left=set(MEMBERS); cycles=[]
    while left:
        a=min(left); o=s=rot(circ(a,ROOT),5*k); cyc=[]
        while 1:
            if s in start: cyc.append(start[s])
            s=B(s); s=C(s) if s in on else A(s)
            if s==o: break
        cycles.append(cyc); left-={x for x,_ in cyc}
    if len(cycles)==1: return None
    first=len(cycles); ans=solve(cycles,rng); assert ans,cycles
    lay(ch0,0); lay(ans[1],1)
    for u in ans[0]: switch(rot(circ((0,0),u),5*k))
    t=trace(rot(circ((0,0),ROOT),5*k)); ok=True
    for a in MEMBERS:
        for u in U: ok&=all(rot(circ(a,u),g) in t for g in range(n))
    return first,ok
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); cnt={}
    for _ in range(int(sys.argv[2]) if len(sys.argv)>2 else 200):
        r=run(rng.randrange(2,7),rng); cnt[r]=cnt.get(r,0)+1
    print({f"{k[0]} cycles, joined: {k[1]}" if k else "already one cycle":v for k,v in cnt.items()})
    assert not any(k and not k[1] for k in cnt)
