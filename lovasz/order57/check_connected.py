# check_connected.py: section 8 of ORDER57.md. No shared code with relations.cpp. Matrices modulo a prime, so it can only see too many equalities.
# 1. the set P and its orbits; the relations used here only make two points of Z meet on an l-gon. 2. the l-gons around Z.
# 3. together with the links of in/links.in (proved in link_prove, link_points): the graph of arcs is connected for all k, n, n'.
import sys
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
allok=True;bad=set()
for K in('57','75'):
    l,m=int(K[0]),int(K[1]);qm,ql=tc(m),tc(l);Q=[[0,1,ql],[1,0,qm],[ql,qm,0]];ID=(1,0,0,0,1,0,0,0,1)
    G=[]
    for i in range(3):
        M=[[int(r==c) for c in range(3)] for r in range(3)];M[i]=[(Q[i][c] if c!=i else p-1) for c in range(3)];G.append(tuple(sum(M,[])))
    mul=lambda A,B:tuple((A[3*i]*B[j]+A[3*i+1]*B[3+j]+A[3*i+2]*B[6+j])%p for i in range(3) for j in range(3))
    def ev(w):
        r=ID
        for ch in w:r=mul(r,G['abc'.index(ch)])
        return r
    assert ev('ab'*3)==ev('bc'*m)==ev('ac'*l)==ID==ev('aa')
    D=['bc'*i+b for i in range(m) for b in('','b')];Hb=['','a','b','ab','ba','aba'];Hc=[w for i in range(l) for w in('ac'*i,'ac'*i+'a')]
    tau={};
    for i in range(-60,61):tau[ev('abac'*i if i>=0 else 'caba'*-i)]=i
    P={}
    eD=[(d,ev(d)) for d in D]
    for al in('','a'):
        for ty,H in(('T',Hb),('L',Hc)):
            for h in H:
                for y,ey in eD:
                    M=mul(mul(ev(al),ey),ev(h))
                    for z,ez in eD:
                        for be in('','a'):
                            if (len(al)+len(y)+len(h)+len(z)+len(be))%2:continue
                            x=mul(mul(M,ez),ev(be))
                            if x in tau:continue
                            P.setdefault(x,[al+y+h+z+be,set()])[1].add(('T' if h in('','a') else ty,('y' if al else 'x')+('y' if be else 'x')))
    c,s=ev('c'),ev('aba')
    def orbit(w):                # element -> sign: the element is p^sign if p is a power of t
        o={ev(w):1};st=[(ev(w),ev(w[::-1]))]
        while st:
            x,xi=st.pop()
            for y,yi in((xi,x),(mul(mul(c,x),c),mul(mul(c,xi),c)),(mul(mul(s,x),s),mul(mul(s,xi),s))):
                if y not in P:continue
                if y in o:
                    if o[y]!=-o[x]:bad.add(w)          # then p = p^-1 in G; must not occur for the relations used below
                    continue
                o[y]=-o[x];st.append((y,yi))
        return o
    reps=[x.split()[0] for x in open(f'in/{K}/W.words')];U=set();tot=0
    for w in reps:o=orbit(w);tot+=len(o);U|=set(o)
    ok=tot==len(U)==len(P) and U==set(P);allok&=ok
    print(f'l={l} m={m}: P has {len(P)} elements, {len(reps)} orbits, the orbits of the list W are disjoint and fill P: {ok}')
    nmD={}
    for d,e in eD:nmD[e]=d
    arc={}
    for i in range(m):
        for b in('','b'):arc['bc'*i+b]=i
    free=lambda z,d:1<=arc[d]<=(m-2 if z=='x' else m-1)
    rows=[x.rstrip('\n').split('|') for x in open('in/links.in') if x[:2]==K]
    for nm in dict.fromkeys(r[1] for r in rows):
        R=[r for r in rows if r[1]==nm];pw=R[0][2].split(';')[0];o=orbit(pw)
        assert pw not in bad;ty=set().union(*[P[x][1] for x in o]);E=[]
        single=all(t=='L' for t,_ in ty) and len({q for _,q in ty})==1
        for z in'xy':
            for d in D:
                if not free(z,d):continue
                g=('a' if z=='y' else '')+d;hit=None
                for i in range(1,l+1):
                    g+='a';eg=ev(g)
                    for be in('','a'):
                        for e,ee in eD:
                            if (len(g)+len(e)+len(be))%2:continue
                            q=mul(mul(eg,ev(e[::-1])),ev(be))
                            if q in tau:h=(tau[q],0)
                            elif q in o:h=(0,o[q])
                            else:continue
                            assert hit is None or hit==(h,be,arc[e]);hit=(h,be,arc[e])
                    if hit:break
                    g+='c'
                (a,b),be,e=hit;z2='y' if be else 'x';assert free(z2,D[2*e]);E.append((z+str(arc[d]),z2+str(e),(a,b,0)))
        n1=len(E)
        for r in R:
            assert arc[r[8]]==arc[r[4][1:]] and r[6].startswith(('a' if r[3][0]=='y' else '')+r[3][1:]) and r[6][len(r[3])-(r[3][0]=='x'):].lstrip('b')[:1]=='a'      # first and last exit are in the arcs named
            E.append((r[3][0]+str(arc[r[3][1:]]),r[4][0]+str(arc[r[4][1:]]),tuple(map(int,r[5].split(',')))))
        nodes=['x'+str(i) for i in range(1,m-1)]+['y'+str(i) for i in range(1,m)]
        adj={}
        for a,b,v in E:adj.setdefault(a,[]).append((b,v));adj.setdefault(b,[]).append((a,tuple(-x for x in v)))
        left=set(nodes);C=[]
        while left:
            r=min(left);pot={r:(0,0,0)};st=[r];cyc=set()
            while st:
                a=st.pop()
                for b,v in adj.get(a,[]):
                    w=tuple(x+y for x,y in zip(pot[a],v))
                    if b in pot:cyc.add(tuple(x-y for x,y in zip(w,pot[b])))
                    else:pot[b]=w;st.append(b)
            left-=set(pot)
            # is (1,0,0) an integer combination of cyc? Hermite form, columns n', n first
            rw=[list(x) for x in cyc if any(x)]
            for col in(2,1):
                while sum(1 for x in rw if x[col])>1:
                    q=min((x for x in rw if x[col]),key=lambda x:abs(x[col]))
                    for x in rw:
                        if x is not q and x[col]:
                            f=x[col]//q[col]
                            for i in range(3):x[i]-=f*q[i]
                rw=[x for x in rw if not x[col]]
            from math import gcd
            gg=0
            for x in rw:gg=gcd(gg,x[0])
            C.append((sorted(pot),gg==1))
        if len(C)==1 and C[0][1]:res='all arcs in one component'
        else:res='NOT SHOWN '+str(C)
        good=single and res[0]!='N';allok&=good
        print(f"   {nm}: coincidences {sorted(ty)}; {n1} l-gon links, {len(R)} other links: {res}")
print('ALL OK' if allok else 'PROBLEM')
