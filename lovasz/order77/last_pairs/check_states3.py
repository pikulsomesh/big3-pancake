# check_states3.py: the states of ORDER77.md with Theorem M (LAST_PAIRS.md): triples with two points in Z are allowed for the pairs in PART. Run in the folder order77.
import sys,os
sys.dont_write_bytecode=True;sys.path.insert(0,'.');HERE=os.path.dirname(os.path.abspath(__file__));SRC=open('check_states.py').read();exec(SRC[:SRC.index('C=cliques(')]);exec(SRC[SRC.index('def cliques('):SRC.index('C=cliques(')])
from itertools import combinations
for x in open('exceptions/in/links2.in'):
    x=x.rstrip('\n').split('|');LINKS.append((x[1].split(';'),x[2],x[3],list(map(int,x[4].split(',')))))
for x in open(HERE+'/in/links3.in'):
    x=x.rstrip('\n').split('|');LINKS.append((x[1].split(';'),x[2],x[3],list(map(int,x[4].split(',')))))
PART={tuple(x.split(': partner')[0].split(' & 2:')) for x in open(HERE+'/in/partner.in')}      # (relation with a dropped triple on this side, relation on the other side): condition M1 is proved
name={}                                     # D elements: canonical index 0..13
for i,d in enumerate(D):name[evm(d)]=i
mD=lambda i,s:name[mul(eD[i][1],evm(s))]
ringx={name[evm(s)] for s in('','b','c','cb')};ringy={name[evm(s)] for s in('','b')}
inv_e=[evm(d[::-1]) for d in D]
def place(g,S):                             # all places z^h x0 or y0 with g in the coset; returns list (type, voltage, exit index)
    out=[]
    for ty_ in 'xy':
        for i in range(14):
            q=mul(g,inv_e[i]);q=mul(q,evm('a')) if ty_=='y' else q
            if q in tau:out.append((ty_,{'t':tau[q]} if tau[q] else {},i))
            else:
                for w in S:
                    if q in orb[w][0]:out.append((ty_,{w:orb[w][0][q]},i))
    return out
def analyse(S):
    """None if Z has coinciding places; else dict with circles"""
    nb={}                                   # exit -> None (free) or place
    for z in 'xy':
        for i in range(14):
            g=mul(evm('a') if z=='y' else ID,eD[i][1])
            if len(place(g,S))!=1:return 'equal'
            p=place(mul(g,evm('a')),S)
            if len(p)>1:return 'equal'
            nb[z,i]=p[0] if p else None
    for z,R in(('x',ringx),('y',ringy)):
        for i in R:assert nb[z,i]
    free=[e for e in nb if nb[e] is None];tri={};two=0
    for z,i in free:
        j=mD(i,'b')
        if nb[z,j] is None:tri[z,i]=((z,j),{})
        else:
            two+=1;ty_,h,e=nb[z,j];tri[z,i]=((ty_,mD(e,'b')),h)     # triangle with two points in Z
            if nb[ty_,mD(e,'b')] is not None:return 'incomplete'
    pie={}
    for z,i in free:
        g=mul(evm('a') if z=='y' else ID,eD[i][1])
        for n in range(1,7):
            g=mul(mul(g,evm('a')),evm('c'));p=place(mul(g,evm('a')),S)
            if p:
                if len(p)>1:return 'equal'
                pie[z,i]=((p[0][0],p[0][2]),p[0][1],n);break
        else:return 'closed?'
    for M in(tri,pie):
        for e,v in M.items():
            if v[0] not in M or M[v[0]][0]!=e:return 'incomplete'
    return free,tri,pie,two//2 if two%2==0 else two/2
def groups(S,S2):
    A=analyse(S)
    if isinstance(A,str):return A
    free,tri,pie,two=A;nm=lambda e:e[0]+str(e[1]);E=[];circ=[];seen=set();noarc=[]
    global nodes;nodes=[nm(e) for e in free]
    for e in free:
        E.append((nm(e),nm(tri[e][0]),tri[e][1]));E.append((nm(e),nm(pie[e][0]),pie[e][1]))
        if e in seen:continue
        C=[];x=e
        while x not in seen:
            C.append(x);seen.add(x);y=tri[x][0]
            if y not in seen:C.append(y);seen.add(y)
            x=pie[y][0]
        a=sum(1 for q in C if nbfree(q,free));c=sum(pie[q][2] for q in C);assert a%2==0 and c%2==0,(C,a,c)
        if not a:noarc.append(nm(C[0]))
        circ.append(([nm(q) for q in C],(a//2+c//2+1)%2))
    for P_,fr,to,(i,j,j2) in LINKS:
        if P_[0] in S and (len(P_)==1 or sw(P_[1]) in S2):
            h={'t':i,P_[0]:j}
            if len(P_)>1:h['~'+P_[1]]=j2
            def ex(s):
                for d in('bc'*int(s[1:]),'bc'*int(s[1:])+'b'):
                    n=s[0]+str(D.index(d))
                    if n in nodes:return n
            if ex(fr) and ex(to):E.append((ex(fr),ex(to),h))
    G=[(sum(f for C,f in circ if C[0] in c)%2,g,c) for c,g in comps(E)]
    if any(set(c)<={x for C,_ in circ if C[0] in noarc for x in C} for _,_,c in G):return 'only dropped triples'
    return G,two,circ
def nbfree(q,free):return (q[0],mD(q[1],'b')) in free
def verdict(G):
    tot=sum(g[0] for g in G)%2;bad=[]
    for r in range(1,len(G)+1):
        for J in combinations(range(len(G)),r):
            if sum(G[i][0] for i in J)%2:continue
            T=any(G[i][1] for i in J)
            if (not T) if r==len(G) else (not T or tot==0):bad.append(J)
    return bad
IMP=set()
def good(S,S2):
    if not S:return True
    T=[w for w in S if w not in Lt]
    if len(T)>1 or any(orb[w][1] for w in S) or any(not any((w,q) in PART for q in S2) for w in T):return False
    R=groups(S,S2)
    if R=='incomplete':IMP.add(S);return True          # S is not the set of all relations that hold
    if isinstance(R,str):return False
    if R[1]!=len(T):return False                       # exactly one dropped triple for each power of t
    return not verdict(R[0])
if __name__=='__main__':
    for w,q in sorted(PART):
        R=groups((w,),(q,))
        if isinstance(R,str):print('side',w,'other side',q,': not used (a circle has no arc:',R+')');continue
        print('side',w,'other side',q,': dropped triples per power of t',R[1],', groups (nodes, odd/even, full):',[(len(g[2]),'odd' if g[0] else 'even','full' if g[1] else '-') for g in R[0]],'usable' if good((w,),(q,)) else 'not usable')
    w='abcbcbacacabcbca';R=groups((w,),(w,));print('pair 4 :',[(len(g[2]),'odd' if g[0] else 'even','full' if g[1] else '-') for g in R[0]],'usable' if good((w,),(w,)) else 'not usable')
    SOLVED={frozenset(x) for x in(('abcbcbabcbcb','abcbabca'),('bcbabcbc','abcbabca'),('bcbcbcbcabcbca','abcbabca'))}          # Theorem S
    TRI=[(('bcbacacacabcbc','bcbcbcacabcbcbcb'),('abcbcbabcbca',)),(('bcbacacabcbc','bcbcbcacabcbcbcb'),('bcbacacabcbc',))]      # excluded, finite: exceptions/in/triples.in
    C=cliques(O,E);B=[S for S in C if not good(S,())];F=[];st=0
    for i,S in enumerate(B):
        for S2 in B[i:]:
            if all((a,b) in X for a in S for b in S2):
                st+=1
                if not any(frozenset((a,b)) in SOLVED for a in S for b in S2) and not any(set(x)<=set(U) and set(y)<=set(V) for x,y in TRI for U,V in((S,S2),(S2,S))) and not good(S,S2) and not good(S2,S):F.append((S,S2))
    F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
    le=lambda A,B:(set(A[0])<=set(B[0]) and set(A[1])<=set(B[1])) or (set(A[0])<=set(B[1]) and set(A[1])<=set(B[0]))
    for x in F:
        if not any(le(y,x) for y in mn):mn.append(x)
    print(len(C),'sets S,',len(B),'not usable alone,',len(IMP),'cannot be complete;',st,'states to check; states with no usable side:',len(F),', minimal:',len(mn))
    for S,S2 in mn:print('  ',S,S2)
