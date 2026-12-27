import sys;sys.argv=['x','77']
from l77 import *
import re,pickle
def rows(f):return [x.rstrip('\n').split('\t') for x in open(DIR+f'out/{f}.tsv') if x[0]!='#']
tau,P=getP();seen,orb=orbits(P)
print('T',[len(T[r]) for r in(2,3,4)],'trivial in Delta',sum(el(word(y))==E for r in T for y in T[r]),'P',len(P),'orbits',len(orb))
out=open('jobs.txt','w');V={}
def job(name,rl,verd):out.write(name+' | '+verd.split(':')[0].split(',')[0].split()[0]+' | '+' '.join(rl)+'\n')
for r in(2,3,4):
    R={canon(ypart(x[1])):x[2] for x in rows(f'T{r}')};print(' T',r,'same list',set(R)==set(T[r]),len(R));V[r]=R
    for y in T[r]:job(f'T{r}:{word(y)}',[word(y)],R[y])
W={}
for x in rows('W'):
    p=x[0][2:];o=seen[el(p)];assert o not in W;W[o]=(p,x[2])
print(' W one line per orbit',len(W)==len(orb))
for o,(p,v) in W.items():job('W:'+p,rel(p),v)
opW=[p for p,v in W.values() if v=='open']
info={}
for p in opW:
    o=orb[seen[el(p)]];k=set().union(*(P[x][1] for x in o));bad=any(len(s)>1 for s in o.values());info[p]=(k,bad);print('  open',p,len(o),sorted(k),'BAD' if bad else '')
def cmp2(name,keyf,want):
    R={}
    for x in rows(name):R[keyf(x[0])]=x[2]
    print(' ',name,len(R),'same keys',set(R)==set(want));return R
fs=frozenset
WW=cmp2('WW',lambda s:fs(s.split(' & ')),[fs(q) for q in itertools.combinations(opW,2)])
for p,q in itertools.combinations(opW,2):job(f'WW:{p}&{q}',rels([p,q]),WW[fs((p,q))])
cr=cmp2('cross',lambda s:fs(s.split(' & 2:')),[fs(q) for q in itertools.combinations_with_replacement(opW,2)])
for p,q in itertools.combinations_with_replacement(opW,2):job(f'X:{p}~{q}',rels([p,sw(q)]),cr[fs((p,q))])
ovv=cmp2('overlap',lambda s:(s[2:].split(' & 2:')[0],canon(ypart(s.split(' & 2:')[1]))),[(p,y) for p in opW for y in T[2]])
for p in opW:
    for y in T[2]:job(f'OV:{p}~{word(y)}',rel(p)+[sw(word(y))],ovv[p,y])
def order(z):
    if not z.startswith('fini'):return 10**9
    q=re.match(r'finite, (order )?(\d+)',z);return int(q[2])*(1 if q[1] else 14)
E2=[canon(ypart(w)) for w in ('abcbabcbcbabcbcbcbabcbcb','abcbcabcbcbcabcbcbcbcbabcbcbcbcbcbcb','abcbcabcbcbcbcbcabcbcbcbcb','abcbcbabcbcbcbcbcbabcbcbabcbcbcbcbcbcb')]
opT=[y for r in(3,4) for y in T[r] if not V[r][y].startswith('exc') and order(V[r][y])>31000 and y not in E2]
TT=cmp2('TT',lambda s:fs(canon(ypart(z[3:])) for z in s.split(' & ')),[fs(q) for q in itertools.combinations(opT,2)])
for p,q in itertools.combinations(opT,2):job(f'TT:{word(p)}&{word(q)}',[word(p),word(q)],TT[fs((p,q))])
adj={p:{q for q in opT if q!=p and not TT[fs((p,q))].startswith('exc') and order(TT[fs((p,q))])>31000} for p in opT};M=[]
def bk(R,A,X):
    if not A and not X:M.append(fs(R))
    for v in list(A):bk(R|{v},A&adj[v],X&adj[v]);A=A-{v};X=X|{v}
bk(set(),set(opT),set());S1={fs(canon(ypart(w)) for w in x.strip().split(' & ')) for x in open(DIR+'in/sets.in') if x.strip()!='none'}
print(' open T',len(opT),'maximal sets',len(M),max(map(len,M)),'same as sets.in',S1==set(M))
for ln in open(DIR+'in/norm_final.in'):
    n,r=ln.rstrip('\n').split('|');job('NF:'+n.replace(' ',''),r.split(';'),{x[0]:x[2] for x in rows('norm_final')}[n])
pw=lambda w,i:w*i if i>=0 else inv(w)*-i
lp=open('prove.txt','w');base=['ababab','ac'*l,'bc'*m];LK=[]
for ln in open(DIR+'in/links.in'):
    nam,p,fr,to,v,w,d1,d2=ln.rstrip('\n').split('|');p=p.split(';');v=list(map(int,v.split(',')))
    z=pw('abac',v[0])+pw(p[0],v[1])+(pw(p[1],v[2]) if len(p)>1 else '');R=rels(p)
    lp.write(' '.join(base+R)+' ; '+w+d1+'a'+inv(d2)+('a' if to[0]=='y' else '')+inv(z)+'\n')
    LK.append((p,fr,to,v,w,d1,d2));pos=[i for i,ch in enumerate(w) if ch=='a' and i>0];assert w[-1]=='a'
    for s in pos[1:-1]:
        for d in D:
            g=w[:s+1]+d;g+='a'*(len(g)%2);job(f'LP:{nam}:{w[:s+1]}:{d or 1}',R+rel(g),'excluded')
for f in('norm_prove','E_prove'):
    for ln in open(DIR+f'in/{f}.in'):
        n,r,t=ln.rstrip('\n').split('|')
        for g in t.split(';'):lp.write(' '.join(base+r.split(';'))+' ; '+g+'\n')
pickle.dump((opW,info,LK,{k:v for k,v in WW.items()},cr,ovv),open('st.pkl','wb'))
