"""Lemma 3 of PROOF.md: the finite check on order types. Independent of tower.py.

A type is a cyclic list of six symbols (i, m): pair i = 0, 1, 2 and move m = 'R' or 'L'.
Cluster A carries the type as it stands. Cluster B carries a copy, matched to A by a shift k of the
pair index and by 'same' or 'flipped' orientation (these are the relabellings available in the proof).
A word is written (i, a, X): X the cluster, a the move that the same body has in cluster A."""
from itertools import permutations
P = [(0,'L'),(0,'R'),(1,'R'),(2,'R'),(1,'L'),(2,'L')]
Q = [(0,'L'),(1,'L'),(2,'L'),(0,'R'),(1,'R'),(2,'R')]
R = [(0,'L'),(1,'L'),(2,'R'),(0,'R'),(2,'L'),(1,'R')]
M = [(0,'L'),(1,'L'),(0,'R'),(2,'R'),(1,'R'),(2,'L')]
O = {'R':'L','L':'R'}
flip = lambda t: [(i,O[m]) for i,m in reversed(t)]
def canon(t):
    return min(tuple(u[r:]+u[:r]) for s in (t,flip(t)) for p in permutations(range(3))
               for u in [[(p[i],m) for i,m in s]] for r in range(6))
move = lambda x: x[1] if x[2]=='A' else O[x[1]]
def clusters(t,k,flipped):
    A = [(i,m,'A') for i,m in t]
    B = [((j+k)%3,O[m],'B') for j,m in (flip(t) if flipped else t)]   # body of a B-word that moves m has A-move O[m]
    nxt = {}
    for c in (A,B):
        for x,y in zip(c,c[1:]+c[:1]): nxt[x]=y
    return nxt
other = lambda x: (x[0],x[1],'B' if x[2]=='A' else 'A')   # last-letter swap: same body, other cluster
tau   = lambda x: (x[0],O[x[1]],x[2])                      # swap inside the body
def glue(nxt,side):
    """side 'end': R turns back by the last-letter swap, L by the body swap; side 'start': the reverse.
    Returns the cycles, each as the list of words whose outer arc is crossed ('end' only)."""
    f = {'R':other,'L':tau} if side=='end' else {'R':tau,'L':other}
    todo=set(nxt); cyc=[]
    while todo:
        x=min(todo); out=[]
        while x in todo:
            todo.remove(x)
            if move(x)=='L': out.append(x)
            y=f[move(x)](x)
            if move(y)=='R': out.append(y)
            x=nxt[y]
        cyc.append(out)
    return cyc
def end_joint(t):
    """classes of the new K-sets over all matchings that give one cycle"""
    res=set()
    for k in range(3):
        for fl in (False,True):
            c=glue(clusters(t,k,fl),'end')
            if len(c)==1:
                assert sorted(c[0])==sorted(clusters(t,k,fl))
                for a in 'RL': res.add(canon([(x[0],move(x)) for x in c[0] if x[1]==a]))
    return res
if __name__=="__main__":
    for name,t,u in (('P',P,Q),('Q',Q,R),('R',R,P)):
        assert canon(u) in end_joint(t); print('end joint of type',name,': one cycle, new K-set of type',{'P':'Q','Q':'R','R':'P'}[name])
    assert any(len(glue(clusters(M,k,f),'start'))==1 for k in range(3) for f in (False,True))
    print('start joint of type M : one cycle')
