# states.py l m : (l,m) = (|ac|,|bc|), both odd.  For all sets S (side 1), S' (side 2) of W relations that may hold together: is one side usable?
# Side = class Side(l,m): D of order m, faces of order l. links from links_l_m.in: side|p;q..|from|to|exponents (t, then the p's of this side, then ~q for the other side)
from lib import *
import os,itertools
from math import gcd
from itertools import combinations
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
class Side:
    def __init__(s,l,m,W):
        s.l,s.m=l,m;N=2*l*m;p=(10**18//N)*N+1
        while not isp(p):p+=N
        s.p=p
        def tc(n):
            g=2
            while True:
                w=pow(g,(p-1)//(2*n),p)
                if all(pow(w,d,p)!=1 for d in range(1,2*n)):return (w+pow(w,p-2,p))%p
                g+=1
        Q=[[0,1,tc(l)],[1,0,tc(m)],[0,0,0]];Q[2][0]=Q[0][2];Q[2][1]=Q[1][2];s.G=[]
        for i in range(3):
            M=[[int(r==c) for c in range(3)] for r in range(3)];M[i]=[(Q[i][c] if c!=i else p-1) for c in range(3)];s.G.append(tuple(sum(M,[])))
        s.ID=(1,0,0,0,1,0,0,0,1)
        s.D=['bc'*i+b for i in range(m) for b in('','b')];s.eD=[s.ev(d) for d in s.D];s.iD=[s.ev(d[::-1]) for d in s.D]
        s.name={e:i for i,e in enumerate(s.eD)};s.A=s.ev('a')
        s.tau={}
        for i in range(-60,61):s.tau[s.ev('abac'*i if i>=0 else 'caba'*-i)]=i
        P=set();H=['ab'*i+e for i in range(3) for e in('','a')]+['ac'*i+e for i in range(l) for e in('','a')]
        for al in('','a'):
            for i,d in enumerate(s.D):
                for h in H:
                    M=s.mul(s.ev(al),s.mul(s.eD[i],s.ev(h)))
                    for j,z in enumerate(s.D):
                        for be in('','a'):
                            if (len(al)+len(d)+len(h)+len(z)+len(be))%2:continue
                            x=s.mul(M,s.eD[j]);x=s.mul(x,s.A) if be else x
                            if x not in s.tau:P.add(x)
        s.P=P;c,sg=s.ev('c'),s.ev('aba');s.orb={};s.bad={}
        for w in W:
            o={s.ev(w):1};st=[(s.ev(w),s.ev(w[::-1]))];bad=False
            while st:
                x,xi=st.pop()
                for y,yi in((xi,x),(s.mul(s.mul(c,x),c),s.mul(s.mul(c,xi),c)),(s.mul(s.mul(sg,x),sg),s.mul(s.mul(sg,xi),sg))):
                    if y not in P:continue
                    if y in o:bad|=o[y]!=-o[x];continue
                    o[y]=-o[x];st.append((y,yi))
            s.orb[w]=o;s.bad[w]=bad
        s.ring={('x',s.name[s.ev(q)]) for q in('','b','c','cb')}|{('y',s.name[s.ev(q)]) for q in('','b')}
        s.mb=[s.name[s.mul(e,s.ev('b'))] for e in s.eD];s.memo={}
    def mul(s,A,B):p=s.p;return tuple((A[3*i]*B[j]+A[3*i+1]*B[3+j]+A[3*i+2]*B[6+j])%p for i in range(3) for j in range(3))
    def ev(s,w):
        r=s.ID
        for ch in w:r=s.mul(r,s.G['abc'.index(ch)])
        return r
    def place(s,g,S):                     # all places z^h x0 / y0 whose coset contains g
        out=[]
        for z in 'xy':
            for i in range(2*s.m):
                q=s.mul(g,s.iD[i]);q=s.mul(q,s.A) if z=='y' else q
                if q in s.tau:out.append((z,{'t':s.tau[q]} if s.tau[q] else {},i))
                else:
                    for w in S:
                        if q in s.orb[w]:out.append((z,{w:s.orb[w][q]},i));break
        return out
    def analyse(s,S):
        if S in s.memo:return s.memo[S]
        s.memo[S]=r=s._an(S);return r
    def _an(s,S):
        nb={};gg={}
        for z in 'xy':
            for i in range(2*s.m):
                g=s.mul(s.A if z=='y' else s.ID,s.eD[i]);gg[z,i]=g
                if len(s.place(g,S))!=1:return 'equal'
                q=s.place(s.mul(g,s.A),S)
                if len(q)>1:return 'equal'
                nb[z,i]=q[0] if q else None
        free=[e for e in nb if nb[e] is None];tri={};two=[];inZ=0
        for z,i in free:
            j=s.mb[i]
            if nb[z,j] is None:tri[z,i]=((z,j),{})
            else:
                two.append((z,i));ty,h,e=nb[z,j];tri[z,i]=((ty,s.mb[e]),h)
                if nb[ty,s.mb[e]] is not None:return 'incomplete'
        pie={}
        for e in free:
            g=gg[e]
            for n in range(1,s.l):
                g=s.mul(s.mul(g,s.A),s.ev('c'));q=s.place(s.mul(g,s.A),S)
                if q:
                    if len(q)>1:return 'equal'
                    pie[e]=((q[0][0],q[0][2]),q[0][1],n);break
            else:return 'closed'
        for M in(tri,pie):
            for e,v in M.items():
                if v[0] not in M or M[v[0]][0]!=e:return 'incomplete'
        circ=[];seen=set();fs=set(free)
        for e in free:
            if e in seen:continue
            C=[];x=e
            while x not in seen:
                C.append(x);seen.add(x);y=tri[x][0]
                if y not in seen:C.append(y);seen.add(y)
                x=pie[y][0]
            a=sum(1 for q in C if (q[0],s.mb[q[1]]) in fs);c=sum(pie[q][2] for q in C);assert a%2==0==c%2
            circ.append((C,(a//2+c//2+1)%2,a//2))
        E=[(e,tri[e][0],tri[e][1]) for e in free]+[(e,pie[e][0],pie[e][1]) for e in free]
        return free,E,circ,two
def comps(nodes,E):
    gens=sorted({g for e in E for g in e[2]}-{'t'})+['t'];ix={g:i for i,g in enumerate(gens)};n=len(gens);adj={};out=[];left=set(nodes)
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
        out.append((set(pot),g==1))
    return out
def groups(sd,S,S2,links):
    A=sd.analyse(S)
    if isinstance(A,str):return A
    free,E,circ,two=A;E=list(E);fs=set(free)
    for P,Q,fr,to,h in links:
        if set(P)<=set(S) and set(Q)<=set(S2) and fr in fs and to in fs:E.append((fr,to,h))
    G=[]
    for c,g in comps(free,E):
        mine=[(f,a) for C,f,a in circ if C[0] in c];G.append((sum(f for f,_ in mine)%2,g,c,sum(a for _,a in mine)))
    return G,two
def bad(G):
    tot=sum(g[0] for g in G)%2;out=[]
    for r in range(1,len(G)+1):
        for J in combinations(range(len(G)),r):
            if sum(G[i][0] for i in J)%2:continue
            T=any(G[i][1] for i in J)
            if (not T) if r==len(G) else (not T or tot==0):out.append(J)
    return out
def verdict(sd,S,S2,links,maxdrop):
    if not S:return 'ok'
    if any(sd.bad[w] for w in S):return 'inverse'          # p = p^-1 up to sign
    R=groups(sd,S,S2,links)
    if R=='incomplete':return 'ok'                         # not the exact set
    if isinstance(R,str):return R
    G,two=R
    if len(two)//2>maxdrop:return 'dropped %d'%(len(two)//2)
    if any(g[3]==0 for g in G):return 'no arc'
    return 'ok' if not bad(G) else 'parity'
def load(l,m):
    op=lambda x,y:[w.split('\t')[0] for w in open(f'W_{x}_{y}.v') if w.rstrip().endswith('open')]
    v={x.split('\t')[0]:x.rstrip('\n').split('\t')[1] for x in open(f'WP_{l}_{m}.v')}
    if os.path.exists(f'WPX_{l}_{m}.v'):v.update({x.split('\t')[0]:x.rstrip('\n').split('\t')[1] for x in open(f'WPX_{l}_{m}.v')})
    return op(l,m),op(m,l),v
def cliques(O,ok):
    out=[()];fr=[()]
    while fr:
        nx=[]
        for C in fr:
            for w in O[(O.index(C[-1])+1 if C else 0):]:
                if all(ok(x,w) for x in C):nx.append(C+(w,))
        out+=nx;fr=nx
    return out
def main():
    l,m=map(int,sys.argv[1:3]);W1,W2,v=load(l,m);fin=len(sys.argv)>3       # third argument: finite pairs count as closed
    shut=lambda n:v[n].startswith('excl') or (fin and v[n].startswith('fini'))
    A,B=Side(l,m,W1),Side(m,l,W2);L1,L2=[],[]
    try:
        for x in open(f'links_{l}_{m}.in'):
            sd,P,Q,fr,to,h=x.rstrip('\n').split('|')[:6];f=lambda y:(y[0],int(y[1:]));(L1 if sd=='1' else L2).append((tuple(P.split(';')),tuple(q for q in Q.split(';') if q),f(fr),f(to),eval(h)))
    except FileNotFoundError:pass
    C1=cliques(W1,lambda a,b:not shut(f'1:{a}&1:{b}'));C2=cliques(W2,lambda a,b:not shut(f'2:{a}&2:{b}'))
    d1,d2=int(os.environ.get('D1','1')),int(os.environ.get('D2','0'))
    V1={S:verdict(A,S,(),L1,d1) for S in C1};V2={S:verdict(B,S,(),L2,d2) for S in C2}
    from collections import Counter
    print('sets',len(C1),len(C2),Counter(V1.values()),Counter(V2.values()));F=[]
    for S in C1:
        if V1[S]=='ok':continue
        for T in C2:
            if V2[T]=='ok' or any(shut(f'1:{a}&2:{b}') for a in S for b in T):continue
            a,b=verdict(A,S,T,L1,d1),verdict(B,T,S,L2,d2)
            if a!='ok' and b!='ok':F.append((S,T,a,b))
    F.sort(key=lambda x:len(x[0])+len(x[1]));mn=[]
    for x in F:
        if not any(set(y[0])<=set(x[0]) and set(y[1])<=set(x[1]) for y in mn):mn.append(x)
    print('failing states',len(F),'minimal',len(mn))
    for x in mn:print(' ',' '.join(x[0]),'/',' '.join(x[1]),'|',x[2],'|',x[3])
    return A,B,mn,V1,V2
if __name__=='__main__':main()
