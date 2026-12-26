"""Lemma 4 of PROOF.md: the finite check behind the joints. It does not involve n, k or c.

A unit has 16 circles u = (l1, r1, l2, r2): the states of the left and right blocks of two neighbouring
regions. A pattern is a set of 5 switched squares ("lines") that joins them in a tree, with u = 0 on
only one line. Four units, one for each member a = (left bit, right bit) of a square Q, are to be joined."""
from itertools import combinations,permutations,product
import random
U=list(product((0,1),repeat=4)); ROOT=(0,0,0,0)
LINES=sorted({(d,tuple(sorted(tuple(u[i]^(b if i==2*d else c if i==2*d+1 else 0) for i in range(4))
              for b in (0,1) for c in (0,1)))) for d in (0,1) for u in U})
def tree(T):
    comp={u:u for u in U}
    for _,l in T:
        roots={comp[u] for u in l}
        if len(roots)<4: return False
        r=min(roots)
        for u in U:
            if comp[u] in roots: comp[u]=r
    return sum(ROOT in l for _,l in T)==1
def block(T):
    """circles in the order in which their outer arcs are passed, after the root's outer arc is passed to the right.
    Entries (u, 1) for a pass to the right, (u, 0) to the left"""
    on=[{u for d,l in T if d==e for u in l} for e in (0,1)]
    u,right=ROOT,1; out=[]
    while 1:
        out.append((u,right)); pos=0 if right else 2          # 0: left of region 1, 1: between, 2: right of region 2
        while 0<=(pos if right else pos-1)<=1:
            g=pos if right else pos-1
            if u in on[g]:                                     # turn back, flipping the block ahead
                v=list(u); v[2*g+right]^=1; u=tuple(v); right^=1
            pos=g+1 if right else g
        if (u,right)==(ROOT,1): return out[1:]
PATTERNS=[(T,block(T)) for T in combinations(LINES,5) if tree(T)]
MEMBERS=[(0,0),(1,0),(0,1),(1,1)]
def join(cycles,used,blocks):
    """cycles: lists of (member, direction). Switch Q at every u in used; return the number of cycles left"""
    nxt={}
    for c in cycles:
        seq=[]
        for a,d in c:
            l=[(a,u,r) for u,r in blocks[a] if u in used]
            seq+=l if d else [(a,u,1-r) for a,u,r in reversed(l)]
        for (a,u,r),(b,v,s) in zip(seq,seq[1:]+seq[:1]):       # leaves the gap on side r, reaches the next one on side 1-s
            nxt[a,u,r]=(b,v,1-s); nxt[b,v,1-s]=(a,u,r)
    left=set(nxt); n=0
    while left:
        e=min(left); n+=1
        while e in left:
            left.remove(e); a,u,s=e
            f=((a[0],1-a[1]) if s==0 else (1-a[0],a[1]),u,s)   # left ends: right block flipped; right ends: left block flipped
            left.remove(f); e=nxt[f]
    return n
def arrangements():
    """all ways to place four blocks, with directions, on two or more cycles"""
    parts=set()
    for lab in product(range(4),repeat=4):
        p=tuple(sorted(tuple(MEMBERS[i] for i in range(4) if lab[i]==c) for c in set(lab)))
        if len(p)>1: parts.add(p)
    for p in sorted(parts):
        yield from map(list,product(*[[[(b[0],1)]+list(zip(q,d)) for q in permutations(b[1:]) for d in product((0,1),repeat=len(b)-1)] for b in p]))
def solve(cycles,rng):
    for m in (1,2,3):
        for _ in range(200 if m==1 else 20000):
            used=rng.sample(U[1:],m); ch={a:rng.randrange(len(PATTERNS)) for a in MEMBERS}
            if join(cycles,set(used),{a:PATTERNS[i][1] for a,i in ch.items()})==1: return used,ch
if __name__=="__main__":
    assert all(len(b)==15 and len({u for u,_ in b})==15 for _,b in PATTERNS)
    print(len(PATTERNS),"patterns"); rng=random.Random(1); count={}
    for c in arrangements():
        s=solve(c,rng); assert s,c
        count[len(c),len(s[0])]=count.get((len(c),len(s[0])),0)+1
    print(sum(count.values()),"arrangements, all can be joined into one cycle")
    for (c,m),v in sorted(count.items()): print(f"  {v} arrangements on {c} cycles with {m} squares")
