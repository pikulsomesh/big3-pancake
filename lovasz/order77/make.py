# make.py STAGE: writes the input files in in/ (one relation or combination per line: name|relator;relator;...). Side 2 = a and b exchanged.
import sys,functools,itertools,re
red=lambda w:functools.reduce(lambda s,c:s[:-1] if s and s[-1]==c else s+c,w,'')
com=lambda x,y:red(x+y+x[::-1]+y[::-1])
sw=lambda s:s.translate(str.maketrans('ab','ba'))
rl=lambda p:[f'c{p}c{p}',f'aba{p}aba{p}']                 # (cp)^2, (aba p)^2
def rels(P):                                              # all p in P are powers of t: they also commute
    R=sum((rl(p) for p in P),[]);return R+[com(P[i],P[j]) for i in range(len(P)) for j in range(i)]
def put(f,L):open(f'in/{f}.in','w').write(''.join(x+'\n' for x in L))
rows=lambda f:[x.rstrip('\n').split('\t') for x in open(f'out/{f}.tsv') if x[0]!='#']
words=lambda f:[x.split()[0] for x in open(f'in/{f}.words') if x.strip()]
t='abac';T=t[::-1]
E1=('abcbabcb','bcbcbcbcbcabca')                          # W relations equivalent to E1
E2=('abcbabcbcbabcbcbcbabcbcb','abcbcabcbcbcabcbcbcbcbabcbcbcbcbcbcb','abcbcabcbcbcbcbcabcbcbcbcb','abcbcbabcbcbcbcbcbabcbcbabcbcbcbcbcbcb')   # equivalent to E2
order=lambda z:(lambda q:int(q[2])*(1 if q[1] else 14))(re.match(r'finite, (order )?(\d+)',z)) if z.startswith('fini') else 10**9
LIM=31000                                                 # finite T cases up to this order are treated as groups, larger ones like open ones
def combo(n):                                             # name of a combination -> its elements, side 2 exchanged
    if ' & 2:' in n:a,b=n.split(' & 2:');return [a,sw(b)]
    return n.split(' & ')
def allowed(P,g,A,B):                                     # relators that hold if t normalises as follows: g A g^-1 = B, A in {t}+P, B in <t>; section 5
    full=A==t or B in(t,T);S=set()
    for q in([t]+P if full else [A]):
        for h in(g,g[::-1]):y=red(h+q+h[::-1]);S|={com(y,t)}|{red(z) for z in rl(y)}
        S.add(com(com(g,'c'),q))
    if A==t and B in(t,T):S|={red(g+q+g[::-1]+(q[::-1] if B==t else q)) for q in P}
    return S
def certs():
    C={}
    for x in open('in/certs.in'):
        x=x.rstrip('\n').split('|');C.setdefault(x[1],([],[]))[x[0]=='R'].append(tuple(x[2:]))
    return C
if __name__=='__main__':
    st=sys.argv[1]
    if st=='1':
        for k in(2,3,4):put(f'T{k}',[f'T{k}:{w}|{w}' for w in words(f'T{k}')])
        put('W',[f"W:{w}|{';'.join(rl(w))}" for w in words('W')])
    if st=='2':
        W=[r[0][2:] for r in rows('W') if r[2]=='open'];S=[(r[0],r[1]) for f in('T3','T4') for r in rows(f) if not r[2].startswith('excl') and order(r[2])>LIM and r[1] not in E2]
        assert all(r[2].startswith('excluded') for r in rows('T2'))
        put('WW',[f"{a} & {b}|{';'.join(rels([a,b]))}" for a,b in itertools.combinations(W,2)])
        put('cross',[f"{a} & 2:{b}|{';'.join(rels([a,sw(b)]))}" for i,a in enumerate(W) for b in W[i:]])
        put('overlap',[f"W:{a} & 2:{r}|{';'.join(rl(a))};{sw(r)}" for a in W for r in words('T2')])
        put('TT',[f'{a[0]} & {b[0]}|{a[1]};{b[1]}' for a,b in itertools.combinations(S,2)])
        r=E2[0];put('E_prove',[f"E1|abcbabcbabacabac|{';'.join([sw('abcbabcbabacabac'),'aabacabacaabacabac','babacabacbabacabac','cabacabaccabacabac','bcbcbcbcbcabcaabacabacabac'])}"]+[f"E1 from {p}|{';'.join(rl(p))}|abcbabcbabacabac" for p in E1]
            +[f"E2|{r}|{';'.join(E2[1:])}"]+[f"E2 from {x}|{x}|{r}" for x in E2[1:]])
        # links
        pw=lambda w,i:w*i if i>=0 else w[::-1]*-i;pr=[];pt=[]
        for ln in open('in/links.in'):
            nm,P,fr,to,v,w,d1,d2=ln.rstrip('\n').split('|');P=P.split(';');i,j,j2=map(int,v.split(','))
            z=pw(t,i)+pw(P[0],j)+(pw(P[1],j2) if len(P)>1 else '')
            pr.append(f"{nm}|{';'.join(rels(P))}|{red(w+d1+'a'+d2[::-1]+('a' if to[0]=='y' else '')+z[::-1])}")
            ix=[i for i,c in enumerate(w) if c=='a' and i>0]
            for s in ix[1:-1]:
                for d in('bc'*i+b for i in range(7) for b in('','b')):
                    g=red(w[:s+1]+d);g=g if len(g)%2==0 else red(g+'a')
                    pt.append(f"{nm}: {w[:s+1]} D in Z, {g}|{';'.join(rels(P))};{';'.join(rl(g))}")
        put('link_prove',pr);put('link_points',list(dict.fromkeys(pt)))
        # normalisers
        pr=[];fi=[]
        for n,(N0,R0) in certs().items():                  # last field k: a normaliser of step k may use the relators of the steps before k
            P=combo(n);base=rels(P);N=[];R=[]
            for k in sorted({x[-1] for x in N0}):
                M=[x[:3] for x in N0 if x[-1]==k];al=set()
                pr.append(f"{n}|{';'.join(base+R)}|{';'.join(red(g+A+g[::-1]+B[::-1]) for g,A,B in M)}")
                N+=M;full=[x for x in N if x[1]==t or x[2] in(t,T)]
                for x in N:
                    al|=allowed(P,*x)
                    for y in full:al|={com(com(x[0],y[0]),t if x in full else x[1]),com(com(y[0],x[0]),t if x in full else x[1])}
                for x,j in R0:
                    if j==k:assert x in al or x[::-1] in al,(n,x);R.append(x)
            assert all(A in[t]+P for _,A,_ in N)
            fi.append(f"{n}|{';'.join(base+R)}")
            for g,A,B in N:                                # B must be a product of t and elements of P
                s={''};gen=[t,T]+P+[p[::-1] for p in P];ok=False
                for _ in range(9):
                    s={red(x+y) for x in s for y in gen}|s
                    if B in s:ok=True;break
                    if len(s)>300000:break
                assert ok,(n,B)
        put('norm_prove',pr);put('norm_final',fi)
    if st=='3':
        S=[r for f in('T3','T4') for r in rows(f) if not r[2].startswith('excl')];nm={r[0]:r[1] for r in S};TT=rows('TT')
        F=[(r[0],r[1]) for r in S if order(r[2])<=LIM]+[(r[0],r[1]) for r in TT if order(r[2])<=LIM]
        V=[r[1] for r in S if order(r[2])>LIM and r[1] not in E2];E={frozenset(nm[x] for x in r[0].split(' & ')) for r in TT if not r[2].startswith('excl') and order(r[2])>LIM};out=[]
        def bk(R,P,X):
            if not P and not X:out.append(sorted(R));return
            for v in list(P):
                N={y for y in V if frozenset((y,v)) in E};bk(R+[v],P&N,X&N);P=P-{v};X=X|{v}
        bk([],set(V),set());out.sort(key=lambda R:(len(R),R));open('in/sets.in','w').write('none\n'+''.join(' & '.join(R)+'\n' for R in out))
        F+=[(r[0],r[1]) for f in('W','overlap') for r in rows(f) if r[2].startswith('fini')]
        v={r[0]:r for f in('WW','cross','norm_final') for r in rows(f) if r[2]!='open'}
        for n in open('in/closers.txt'):
            r=v[n.strip()]
            if r[2].startswith('fini'):F.append((r[0],r[1]))
        F=list(dict.fromkeys(F));put('finite',[f'{a}|{b}' for a,b in F])
        print(len(V),'relations T3, T4 and',len(E),'pairs treated as open,',len(out),'maximal sets, largest',max(map(len,out)),';',len(F),'finite groups')
