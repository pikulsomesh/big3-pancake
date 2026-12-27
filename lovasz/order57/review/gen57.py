from lists57 import *
import collections
def rows(f):return [x.rstrip('\n').split('\t') for x in open(DIR+f'out/{f}.tsv') if x[0]!='#']
tau,P=getP();seen,orb=orbits(P)
print(K,'T',[len(T[r]) for r in(2,3,4)],'trivial in Delta:',sum(el(word(y))==E for r in T for y in T[r]),'P',len(P),'orbits',len(orb))
out=open(f'jobs{K}.txt','w');V={}
def job(name,rl,verd):out.write(name+' | '+verd.split(':')[0].split(',')[0].split()[0]+' | '+' '.join(rl)+'\n')
for r in(2,3,4):
    R={canon(ypart(x[1])):x[2] for x in rows(f'{K}/T{r}')};print(' T',r,'same list',set(R)==set(T[r]),len(R));V[r]=R
    for y in T[r]:job(f'T{r}:{word(y)}',[word(y)],R[y])
W={};
for x in rows(f'{K}/W'):
    p=x[0][2:];o=seen[el(p)];assert o not in W;W[o]=(p,x[2])
print(' W one line per orbit',len(W)==len(orb))
for o,(p,v) in W.items():job('W:'+p,rel(p),v)
opW=[p for p,v in W.values() if v=='open'];
for p in opW:
    o=orb[seen[el(p)]];k=set().union(*(P[x][1] for x in o));print('  open',p,'orbit',len(o),sorted(k),'p=p^-1 forced' if any(len(s)>1 for s in o.values()) else '')
WW={frozenset(y[2:] for y in x[0].split(' & ')):x[2] for x in rows(f'{K}/WW')};assert set(WW)=={frozenset(q) for q in itertools.combinations(opW,2)}
for p,q in itertools.combinations(opW,2):job(f'WW:{p}&{q}',rels([p,q]),WW[frozenset((p,q))])
opT=[y for r in(3,4) for y in T[r] if V[r][y]=='open'];TT={frozenset(canon(ypart(y[3:])) for y in x[0].split(' & ')):x[2] for x in rows(f'{K}/TT')};assert set(TT)=={frozenset(q) for q in itertools.combinations(opT,2)}
for p,q in itertools.combinations(opT,2):job(f'TT:{word(p)}&{word(q)}',[word(p),word(q)],TT[frozenset((p,q))])
# own maximal sets
adj={p:{q for q in opT if q!=p and TT[frozenset((p,q))]=='open'} for p in opT};M=[]
def bk(R,A,X):
    if not A and not X:M.append(frozenset(R))
    for v in list(A):bk(R|{v},A&adj[v],X&adj[v]);A=A-{v};X=X|{v}
bk(set(),set(opT),set());S={frozenset(canon(ypart(w)) for w in x.strip().split(' & ')) for x in open(DIR+f'in/{K}/sets.in') if x.strip()!='none'}
print(' maximal sets',len(M),max(map(len,M)),'same as sets.in',S==set(M))
BAD={'57':['abcbcacbca','abcbcbabcbca','abcbcbcacbcbca','bcbacacabcbc','bcbacabcbc'],'75':['abcbcacbca','abcbcbabcbca','bcbacacabcbc','bcbacacacabcbc','bcbcacabcbcb','bcbacabcbc','abcbacacabca','abcbacacacabca','abcbcbacabcbca+abcbcbacacabcbca']}
# overlap: this side bad, T2 of the other side (own list: words of <b,c> with |bc|=l)
import subprocess
ot=subprocess.run([sys.executable,'-c','from lists57 import *;print(" ".join(word(y) for y in T[2]))',K[::-1]],capture_output=True,text=True).stdout.split()
for b in BAD[K]:
    for w in ot:job(f'OV:{b}~{w}',rels(b.split('+'))+[sw(w)],'excluded')
if K=='57':
    vc={tuple(x[0].replace('exchanged ','').replace('W:','').split(' & ')):x[2] for x in rows('57/cross')};assert len(vc)==45
    for a in BAD['57']:
        for b in BAD['75']:job(f'X:{a}~{b}',rels([a]+[sw(x) for x in b.split('+')]),vc[a,b])
# links: own reading of links.in
pw=lambda w,i:w*i if i>=0 else inv(w)*-i
lp=open(f'prove{K}.txt','w');base=['aa','bb','cc','ababab','ac'*l,'bc'*m]
for ln in open(DIR+'in/links.in'):
    KK,nam,p,fr,to,v,w,d1,d2=ln.rstrip('\n').split('|')
    if KK!=K:continue
    p=p.split(';');v=list(map(int,v.split(',')));z=pw('abac',v[0])+pw(p[0],v[1])+(pw(p[1],v[2]) if len(p)>1 else '')
    R=rels(p);tgt=w+d1+'a'+inv(d2)+('a' if to[0]=='y' else '')+inv(z);lp.write(' '.join(base[3:]+R)+' ; '+tgt+'\n')
    pos=[i for i,ch in enumerate(w) if ch=='a' and i>0];assert w[-1]=='a'
    for s in pos[1:-1]:
        for d in D:
            g=w[:s+1]+d;g+='a'*(len(g)%2);job(f'LP:{nam}:{w[:s+1]}:{d or 1}',R+rel(g),'excluded')
