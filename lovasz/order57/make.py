# make.py STAGE: writes the input files in in/ from in/lm/*.words and the verdicts in out/lm/*.tsv.   57 means l=5, m=7; 75 means l=7, m=5.
# Side 2 = a and b exchanged. All words of the lists cross and norm are written for 57, with the relations of 75 exchanged.
import sys,functools,itertools
red=lambda w:functools.reduce(lambda s,c:s[:-1] if s and s[-1]==c else s+c,w,'')
com=lambda x,y:red(x+y+x[::-1]+y[::-1])
sw=lambda s:s.translate(str.maketrans('ab','ba'))
rl=lambda p:[f'c{p}c{p}',f'aba{p}aba{p}']                 # (cp)^2, (aba p)^2
def rels(P):                                              # all p in P are powers of t: they also commute
    R=sum((rl(p) for p in P),[]);return R+[com(P[i],P[j]) for i in range(len(P)) for j in range(i)]
def put(f,L):open(f'in/{f}.in','w').write(''.join(x+'\n' for x in L))
rows=lambda f:[x.rstrip('\n').split('\t') for x in open(f'out/{f}.tsv') if x[0]!='#']
words=lambda f:[x.split()[0] for x in open(f'in/{f}.words') if x.strip()]
BAD={'57':['abcbcacbca','abcbcbabcbca','abcbcbcacbcbca','bcbacacabcbc','bcbacabcbc'],
     '75':['abcbcacbca','abcbcbabcbca','bcbacacabcbc','bcbacacacabcbc','bcbcacabcbcb','bcbacabcbc','abcbacacabca','abcbacacacabca','abcbcbacabcbca+abcbcbacacabcbca']}
GOOD={'57':['bcbcbacabcbcbc','bcbcbcbacacbcbcb','abcbacabca','abcbcbacabcbca','abcbcbacacabcbca'],'75':['abcbacabca','abcbcbacabcbca','abcbcbacacabcbca']}
t='abac';st=sys.argv[1]
if st=='1':
    for K in('57','75'):
        for k in(2,3,4):put(f'{K}/T{k}',[f'T{k}:{w}|{w}' for w in words(f'{K}/T{k}')])
        put(f'{K}/W',[f"W:{w}|{';'.join(rl(w))}" for w in words(f'{K}/W')])
if st=='2':
    for K in('57','75'):
        W=[r[0][2:] for r in rows(f'{K}/W') if r[2]=='open'];assert set(W)=={x for x in BAD[K]+GOOD[K] if '+' not in x},W
        assert all(r[2].startswith('excluded') for r in rows(f'{K}/T2'))
        put(f'{K}/WW',[f"W:{a} & W:{b}|{';'.join(rels([a,b]))}" for a,b in itertools.combinations(W,2)])
        T=[(r[0],r[1]) for f in('T3','T4') for r in rows(f'{K}/{f}') if r[2]=='open']
        put(f'{K}/TT',[f'{a[0]} & {b[0]}|{a[1]};{b[1]}' for a,b in itertools.combinations(T,2)])
        put(f'{K}/overlap',[f"W:{b} & exchanged T2:{r}|{';'.join(rels(b.split('+')))};{sw(r)}" for b in BAD[K] for r in words(f'{K[::-1]}/T2')])
    put('57/cross',[f"W:{a} & exchanged W:{b}|{';'.join(rels([a]+[sw(x) for x in b.split('+')]))}" for a in BAD['57'] for b in BAD['75']])
    p='abcbcacbca';q=sw(p);g='bcaca';x='bcacbcacb';R=';'.join(rels([p,q]))
    put('57/norm_prove',[f"W:{p} on both sides|{R}|{red(g+t+g[::-1]+q)};{red(x+t+x[::-1]+t)}"])
    put('57/norm_finite',[f"W:{p} on both sides, normaliser relation|{R};{com(com(x,g),t)}"])
    # links: name;path data -> closed words, and the statements that the inner points of the paths are not in Z
    pw=lambda w,i:w*i if i>=0 else w[::-1]*-i
    pr={'57':[],'75':[]};pt={'57':[],'75':[]}
    for ln in open('in/links.in'):
        K,nm,P,fr,to,v,w,d1,d2=ln.rstrip('\n').split('|');P=P.split(';');i,j,j2=map(int,v.split(','));m=int(K[1])
        assert w.startswith(('a' if fr[0]=='y' else '')+fr[1:]) and w[-1]=='a'
        z=pw(t,i)+pw(P[0],j)+(pw(P[1],j2) if len(P)>1 else '')
        pr[K].append(f"{nm}|{';'.join(rels(P))}|{red(w+d1+'a'+d2[::-1]+('a' if to[0]=='y' else '')+z[::-1])}")
        ix=[i for i,c in enumerate(w) if c=='a' and i>0]
        for s in ix[1:-1]:
            for d in('bc'*i+b for i in range(m) for b in('','b')):
                g=red(w[:s+1]+d);g=g if len(g)%2==0 else red(g+'a')
                pt[K].append(f"{nm}: {w[:s+1]} D in Z, {g}|{';'.join(rels(P))};{';'.join(rl(g))}")
    for K in pr:put(f'{K}/link_prove',pr[K]);put(f'{K}/link_points',list(dict.fromkeys(pt[K])))
if st=='3':
    for K in('57','75'):
        F=[f'{r[0]}|{r[1]}' for f in['T3','T4','W','TT','WW']+(['cross','norm_finite'] if K=='57' else []) for r in rows(f'{K}/{f}') if r[2].startswith('finite')]
        put(f'{K}/finite',F)
        assert not[r for r in rows(f'{K}/overlap')+rows(f'{K}/link_points') if not r[2].startswith('excluded')]
        # maximal sets of open relations of T3, T4 in which every pair is open
        V=[(r[0],r[1]) for f in('T3','T4') for r in rows(f'{K}/{f}') if r[2]=='open'];rel=dict(V);V=[a for a,_ in V]
        E={frozenset(r[0].split(' & ')) for r in rows(f'{K}/TT') if r[2]=='open'};out=[]
        def bk(R,P,X):
            if not P and not X:out.append(R);return
            for v in list(P):
                N={u for u in V if frozenset((u,v)) in E};bk(R+[v],P&N,X&N);P=P-{v};X=X|{v}
        bk([],set(V),set());L=sorted((sorted(rel[v] for v in R) for R in out),key=lambda R:(len(R),R))
        open(f'in/{K}/sets.in','w').write('none\n'+''.join(' & '.join(R)+'\n' for R in L))
        print(f"{K}: {len(F)} finite groups; {len(V)} open relations T3, T4 with {len(E)} open pairs, {len(L)} maximal sets, largest {max(map(len,L))}")
        print('   open pairs of W:',[r[0] for r in rows(f'{K}/WW') if r[2]=='open'])
    print('   open lines of cross:',[r[0] for r in rows('57/cross') if r[2]=='open'])
