# check_states2.py: section 5 of EXCEPTIONS.md. Run in the folder order77. Uses the first part of check_states.py (lists, coincidences, l-gons, links).
import sys;sys.path.insert(0,'.')
SRC=open('check_states.py').read();exec(SRC[:SRC.index('C=cliques(')]);exec(SRC[SRC.index('def cliques('):SRC.index('C=cliques(')])
from itertools import combinations
for x in open('exceptions/in/links2.in'):
    x=x.rstrip('\n').split('|');LINKS.append((x[1].split(';'),x[2],x[3],list(map(int,x[4].split(',')))))
IMP=set()
def segments(S):
    out=[]
    for a,wl in walks:
        for i,cand in enumerate(wl,1):
            hit=None
            for q,z2,e in cand:
                if q in tau:h={'t':tau[q]}
                else:
                    w=next((w for w in S if q in orb[w][0]),None)
                    if w is None:continue
                    h={w:orb[w][0][q]}
                hit=(a,z2+str(e),h,i-1);break
            if hit:out.append(hit);break
    assert len(out)==22;return out
def good(S,S2):
    if not S:return True
    if any(w not in Lt for w in S):return False
    L=segments(S);flag={}
    from collections import Counter
    if Counter((e[0],e[1],e[3]) for e in L)!=Counter((e[1],e[0],e[3]) for e in L):IMP.add(S);return True      # going back along the same l-gon gives other returns: S is not the set of all relations that hold
    for c,_ in comps([e[:3] for e in L]):
        n=sum(e[3] for e in L if e[0] in c);assert n%2==0;flag[tuple(c)]=(len(c)+n//2+1)%2      # contribution of the circle: a+c+1
    E=[e[:3] for e in L]
    for P_,fr,to,(i,j,j2) in LINKS:
        if P_[0] in S and (len(P_)==1 or sw(P_[1]) in S2):
            h={'t':i,P_[0]:j}
            if len(P_)>1:h['~'+P_[1]]=j2
            E.append((fr,to,h))
    G=[(sum(f for d,f in flag.items() if d[0] in c)%2,g) for c,g in comps(E)];tot=sum(f for f,_ in G)%2
    for r in range(1,len(G)+1):
        for J in combinations(range(len(G)),r):
            if sum(G[i][0] for i in J)%2:continue                   # a component of this kind has an even stabiliser
            T=any(G[i][1] for i in J)
            if r==len(G):
                if not T:return False
            elif not T or tot==0:return False
    return True
if __name__=='__main__':
    SOLVED={frozenset(x) for x in(('abcbcbabcbcb','abcbabca'),('bcbabcbc','abcbabca'),('bcbcbcbcabcbca','abcbabca'))}          # Theorem S
    TRI=[(('bcbacacacabcbc','bcbcbcacabcbcbcb'),('abcbcbabcbca',)),(('bcbacacabcbc','bcbcbcacabcbcbcb'),('bcbacacabcbc',))]      # excluded, finite: in/triples.in
    C=cliques(O,E);B=[S for S in C if not good(S,())];F=[]
    for i,S in enumerate(B):
        for S2 in B[i:]:
            if all((a,b) in X for a in S for b in S2) and not any(frozenset((a,b)) in SOLVED for a in S for b in S2) and not any(set(x)<=set(U) and set(y)<=set(V) for x,y in TRI for U,V in((S,S2),(S2,S))) and not good(S,S2) and not good(S2,S):F.append((S,S2))
    F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
    le=lambda A,B:(set(A[0])<=set(B[0]) and set(A[1])<=set(B[1])) or (set(A[0])<=set(B[1]) and set(A[1])<=set(B[0]))
    for x in F:
        if not any(le(y,x) for y in mn):mn.append(x)
    print('sets S that cannot be complete:',len(IMP));print(len(C),len(B),'failing',len(F),'minimal',len(mn))
    for S,S2 in mn:print('  ',S,S2)
