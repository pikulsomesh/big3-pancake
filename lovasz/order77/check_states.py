# check_states.py: section 5. Which sets S (side 1) and S2 (side 2) of W relations can hold together, and which leave both sides unusable?
# Reads out/W, WW, cross, overlap, norm_final (first program; compare.py has checked the second one), in/links.in, in/closers.txt, in/exceptions.txt.
import itertools
from math import gcd
from make import rows,sw,E1
l=m=7
ty={x.split()[0]:x.split()[1:] for x in open('in/W.words')}     # types of coincidences
W=[r[0][2:] for r in rows('W') if r[2]=='open']
def isp(n):
    d,s=n-1,0
    while d%2==0:d//=2;s+=1
    for a in(2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
p=70*10**17+1
while not isp(p):p+=70
def tc(n):
    g=2
    while True:
        w=pow(g,(p-1)//(2*n),p)
        if pow(w,n,p)!=1 and pow(w,2,p)!=1:return (w+pow(w,p-2,p))%p
        g+=1
qm=ql=tc(7);Q=[[0,1,ql],[1,0,qm],[ql,qm,0]];ID=(1,0,0,0,1,0,0,0,1);G=[]
for i in range(3):
    M=[[int(r==c) for c in range(3)] for r in range(3)];M[i]=[(Q[i][c] if c!=i else p-1) for c in range(3)];G.append(tuple(sum(M,[])))
mul=lambda A,B:tuple((A[3*i]*B[j]+A[3*i+1]*B[3+j]+A[3*i+2]*B[6+j])%p for i in range(3) for j in range(3))
def evm(w):
    r=ID
    for ch in w:r=mul(r,G['abc'.index(ch)])
    return r
D=['bc'*i+b for i in range(m) for b in('','b')];eD=[(d,evm(d)) for d in D];Hb=['','a','b','ab','ba','aba'];Hc=[w for i in range(l) for w in('ac'*i,'ac'*i+'a')]
tau={evm('abac'*i if i>=0 else 'caba'*-i):i for i in range(-60,61)}
P={}
for al in('','a'):
    for t_,H in(('T',Hb),('L',Hc)):
        for h in H:
            for y,ey in eD:
                M=mul(mul(evm(al),ey),evm(h))
                for z,ez in eD:
                    for be in('','a'):
                        if (len(al)+len(y)+len(h)+len(z)+len(be))%2:continue
                        x=mul(mul(M,ez),evm(be))
                        if x not in tau:P.setdefault(x,set()).add('T' if h in('','a') else t_)
c,s=evm('c'),evm('aba')
def orbit(w):
    o={evm(w):1};st=[(evm(w),evm(w[::-1]))];bad=False
    while st:
        x,xi=st.pop()
        for y,yi in((xi,x),(mul(mul(c,x),c),mul(mul(c,xi),c)),(mul(mul(s,x),s),mul(mul(s,xi),s))):
            if y not in P:continue
            if y in o:bad|=o[y]!=-o[x];continue
            o[y]=-o[x];st.append((y,yi))
    return o,bad
orb={w:orbit(w) for w in W}
Lt=[w for w in W if not orb[w][1] and all(P[x]=={'L'} for x in orb[w][0])]          # only l-gon coincidences
arc={};
for i in range(m):
    for b in('','b'):arc['bc'*i+b]=i
free=lambda z,d:1<=arc[d]<=(m-2 if z=='x' else m-1)
# steps along l-gons: from each arc end the list of (group element at i-th a, ...) -> candidates (q, side, arc)
walks=[]
for z in'xy':
    for d in D:
        if not free(z,d):continue
        g=('a' if z=='y' else '')+d;wl=[]
        for i in range(1,l+1):
            g+='a';eg=evm(g);cand=[]
            for be in('','a'):
                for e,ee in eD:
                    if (len(g)+len(e)+len(be))%2:continue
                    q=mul(mul(eg,evm(e[::-1])),evm(be))
                    if q in tau or q in P:cand.append((q,'y' if be else 'x',arc[e]))
            wl.append(cand);g+='c'
        walks.append((z+str(arc[d]),wl))
nodes=['x'+str(i) for i in range(1,m-1)]+['y'+str(i) for i in range(1,m)]
memo={}
def lgon(S):                     # links with voltages {generator: exponent}
    if S in memo:return memo[S]
    E=[]
    for a,wl in walks:
        hit=None
        for cand in wl:
            for q,z2,e in cand:
                if q in tau:h={'t':tau[q]}
                else:
                    w=next((w for w in S if q in orb[w][0]),None)
                    if w is None:continue
                    h={w:orb[w][0][q]}
                hit=(a,z2+str(e),h);break
            if hit:break
        E.append(hit)
    memo[S]=E;return E
LINKS=[]
for x in open('in/links.in'):
    x=x.rstrip('\n').split('|');LINKS.append((x[1].split(';'),x[2],x[3],list(map(int,x[4].split(',')))))
def comps(E):                    # components of the graph of arcs, and whether (1,0,..) is in the lattice of voltages of each
    gens=sorted({g for e in E for g in e[2]}-{'t'})+['t'];ix={g:i for i,g in enumerate(gens)};n=len(gens)
    adj={};out=[];left=set(nodes)
    for e in E:
        v=[0]*n
        for g,x in e[2].items():v[ix[g]]=x
        adj.setdefault(e[0],[]).append((e[1],v));adj.setdefault(e[1],[]).append((e[0],[-x for x in v]))
    while left:
        r=min(left);pot={r:[0]*n};st=[r];cyc=set()
        while st:
            a=st.pop()
            for b,v in adj.get(a,[]):
                w=[x+y for x,y in zip(pot[a],v)]
                if b in pot:cyc.add(tuple(x-y for x,y in zip(w,pot[b])))
                else:pot[b]=w;st.append(b)
        left-=set(pot);rw=[list(x) for x in cyc if any(x)]
        for col in range(n-1):
            while sum(1 for x in rw if x[col])>1:
                q=min((x for x in rw if x[col]),key=lambda x:abs(x[col]))
                for x in rw:
                    if x is not q and x[col]:
                        f=x[col]//q[col]
                        for i in range(n):x[i]-=f*q[i]
            rw=[x for x in rw if not x[col]]
        g=0
        for x in rw:g=gcd(g,x[-1])
        out.append((sorted(pot),g==1))
    return out
xy={w for w in W if any(t[:2]=='xy' for t in ty[w])}
def conn(E,S):
    C=comps(E)
    if not all(g for _,g in C):return False
    if len(C)==1:return True
    return len(C)==2 and all(len({n[0] for n in c})==1 for c,_ in C) and not any(w in xy for w in S)   # all x arcs, all y arcs: parity
def usable(S,S2):
    if not S:return True
    if any(w not in Lt for w in S):return False
    E=[e[:3] for e in lgon(S)]
    for P_,fr,to,(i,j,j2) in LINKS:
        if P_[0] in S and (len(P_)==1 or sw(P_[1]) in S2):
            h={'t':i,P_[0]:j}
            if len(P_)>1:h['~'+P_[1]]=j2
            E.append((fr,to,h))
    return conn(E,S)
v={r[0]:r[2] for f in('WW','cross','norm_final') for r in rows(f) if r[2]!='open'}
cl={x.strip() for x in open('in/closers.txt')};assert all(n in v for n in cl)      # closers: excluded, or finite and then in in/finite.in
fin={x.split('|')[0] for x in open('in/finite.in')};assert all(v[n].startswith('excl') or n in fin for n in cl)
single={n for n in cl if '&' not in n};O=[w for w in W if w not in single and w not in E1]
shut=lambda n:n in cl or v.get(n,'').startswith('excl')
E={(a,b) for a in O for b in O if a!=b and not shut(f'{a} & {b}') and not shut(f'{b} & {a}')}
X={(a,b) for a in O for b in O if not shut(f'{a} & 2:{b}') and not shut(f'{b} & 2:{a}')}
def cliques(O,E):
    out=[()]
    fr=[()]
    while fr:
        nx=[]
        for C in fr:
            for w in O[(O.index(C[-1])+1 if C else 0):]:
                if all((w,x) in E for x in C):nx.append(C+(w,))
        out+=nx;fr=nx
    return out
C=cliques(O,E);B=[S for S in C if not usable(S,())];F=[]
print(len(W),'W relations not excluded,',len(Lt),'of them with l-gon coincidences only;',len(O),'without E1;',len(E)//2,'pairs on one side,',len({frozenset(x) for x in X}),'pairs across;',len(C),'sets S, largest',max(map(len,C)),';',len(B),'of them do not make a side usable alone')
# overlap condition for the other side
ov={}
for r in rows('overlap'):
    if r[2]=='open' or (r[2].startswith('fini') and r[0] not in fin):a,b=r[0][2:].split(' & 2:');ov.setdefault(a,set()).add(b)
bad=set()
for S in B:bad|=set.intersection(*[ov.get(w,set()) for w in S]) and {(S,tuple(sorted(set.intersection(*[ov.get(w,set()) for w in S]))))}
print('S does not make side 1 usable and the overlap condition of side 2 is not proved:',sorted(bad))
for i,S in enumerate(B):
    for S2 in B[i:]:
        if all((a,b) in X for a in S for b in S2) and not usable(S,S2) and not usable(S2,S):F.append((S,S2))
F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
le=lambda A,B:(set(A[0])<=set(B[0]) and set(A[1])<=set(B[1])) or (set(A[0])<=set(B[1]) and set(A[1])<=set(B[0]))
for x in F:
    if not any(le(y,x) for y in mn):mn.append(x)
print(len(F),'states with no usable side, minimal ones:')
for S,S2 in sorted(mn):print('  ',' '.join(S),'/',' '.join(S2))
ex=[tuple(x.split()) for x in open('in/exceptions.txt')]
same={frozenset((S[0],S2[0])) for S,S2 in mn}=={frozenset(x) for x in ex} and all(len(S)==len(S2)==1 for S,S2 in mn) and len(mn)==len(ex)
print('equal to in/exceptions.txt:',same);assert same and all(S==('abcbabca',) or 'abcbabca' in S for S,_ in bad)
