# make.py STAGE: writes the input files in in/ from the verdicts in out/.  side 2 = a and b exchanged.
import sys,itertools
sw=lambda s:s.translate(str.maketrans('ab','ba'))
def red(w):
    s=[]
    for c in w:
        if s and s[-1]==c:s.pop()
        else:s.append(c)
    return ''.join(s)
relW=lambda p:f"c{p}c{p};aba{p}aba{p}"      # (cp)^2, (aba p)^2
# c(bcbcbacacbcb)c = (cb)^3 acac bcbc = bcb(cacac)bcbc = bcbacacabcbc: same orbit, we use the second word (W2)
alias={'bcbcbacacbcb':'bcbacacabcbc'}
words=lambda f:[alias.get(x.split()[0],x.split()[0]) for x in open(f'in/{f}.words') if x.strip()]
rows=lambda f:[x.rstrip('\n').split('\t') for x in open(f'out/{f}.tsv') if x[0]!='#']
def put(f,L):open(f'in/{f}.in','w').write('\n'.join(L)+'\n')
W1,W2,W3,W4='abcbcacbca','bcbacacabcbc','abcbacabca','bcbacabcbc'
st=sys.argv[1]
if st=='1':
    for k in 2,3,4:put(f'T{k}',[f'T{k}:{w}|{w}' for w in words(f'T{k}')])
    put('W',[f'W:{w}|{relW(w)}' for w in words('W')])
if st=='2':
    op={};fin=[]
    for f in('T3','T4','W'):
        for r in rows(f):
            if r[2]=='open':op[r[0]]=r[1]
            elif r[2].startswith('finite'):fin.append(f'{r[0]}|{r[1]}')
    ws=[k for k in op if k[0]=='W']
    assert set(ws)=={'W:'+w for w in(W1,W2,W3,W4)},ws
    good=[k for k in op if k not in('W:'+W1,'W:'+W2)]
    put('same',[f'{x} & {y}|{op[x]};{op[y]}' for x,y in itertools.combinations(good,2)])
    o2=[r[1] for r in rows('T2')]
    put('cross',[f'W:{W4} & exchanged T2:{w}|{relW(W4)};{sw(w)}' for w in o2]+[f'W:{W4} & exchanged W:{W4}|{relW(W4)};{sw(relW(W4))}'])
    open('in/fin1.in','w').write('\n'.join(fin)+'\n')
    # step W1, W2: g normalises <t>: g p g^-1 = t^e or g t g^-1 = t^e; then two elements of Aut<t> commute
    t='abac';T='caba';inv=lambda w:w[::-1];com=lambda x,y:red(x+y+inv(x)+inv(y))
    x='bcacbcacb'                                  # x t x^-1 = t^-1
    pr=[];fi=[];od=[];co=[]
    for nm,p,G,X in(('W1',W1,[('bcbca',-1),('bacbca',1)],[com(com(x,'bcbca'),t),com(red('bcbca'+'bacbca'+t+inv('bcbca'+'bacbca')),t)]),
                    ('W2',W2,[('acbcb',-1)],[com(com('acbcb',x),t)])):
        pr.append(f"{nm}|{relW(p)}|"+';'.join([red(g+p+inv(g)+(T if e==1 else t)) for g,e in G]+[red(x+t+inv(x)+t)]))
        R=relW(p)+';'+';'.join(X);fi.append(f"{nm}+|{R}");od.append(f"{nm}+|{R}|{t*20}")
        co+=[f"{nm}+ p=t^{n}|{R};{red(p+T*n)}" for n in range(20)]
    put('W12_prove',pr);put('W12_finite',fi);put('W12_order',od);put('W12_collapse',co)
    # step W3
    q1='abcacbcbcbcacabcbc';q2='abcbcacbcbcbacbcbcacbacbcbcbcbabcb'
    put('W3_prove',[f"W3|{relW(W3)}|{q1+W3};{q2+t}"])
    D=[('bc'*k+b) for k in range(5) for b in('','b')];L=[]
    for nm,u in(('u2','abcbcacbcbcba'),('u3','abcbcacbcbcbacbcbca')):
        for d in D:
            w=u+d if len(u+d)%2==0 else red(u+d+'a')
            L.append(f"W3 & {nm} in Z: {w} in <t>|{relW(W3)};{relW(w)}")
    put('W3_points',L)
if st=='3':
    F=[x.strip() for x in open('in/fin1.in')]
    for f in('same','cross'):F+=[f'{r[0]}|{r[1]}' for r in rows(f) if r[2].startswith('finite')]
    put('finite',F)
    # sets of open T relations that can hold together
    T=[r for f in('T3','T4') for r in rows(f) if r[2]=='open'];P=[r[0].split(' & ') for r in rows('same') if r[2]=='open'];tt=[p for p in P if all(x[0]=='T' for x in p)]
    rel={r[0]:r[1] for r in T};S=[()]+[(k,) for k in rel]+[tuple(p) for p in tt]
    k=3
    while True:
        C=[c for c in itertools.combinations(rel,k) if all(list(x) in tt for x in itertools.combinations(c,2))]
        if not C:break
        S+=C;k+=1
    open('in/sets.in','w').write('\n'.join(' & '.join(rel[x] for x in s) or 'none' for s in S)+'\n')
    print(len(F),'finite groups;',len(S),'sets of T relations;','open pairs:',P)
