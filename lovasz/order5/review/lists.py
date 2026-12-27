# own generation of T2,T3,T4,P and own table for the 18 sets
import itertools,sys,functools
O=(0,0);I=(1,0);F=(0,1)
def mul(x,y): return (x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
def add(x,y): return (x[0]+y[0],x[1]+y[1])
off={(0,1):I,(0,2):F,(1,2):F}
def gen(i):
    M=[[I if r==c else O for c in range(3)] for r in range(3)]
    for c in range(3): M[i][c]=(-1,0) if c==i else off[tuple(sorted((i,c)))]
    return tuple(map(tuple,M))
def mm(A,B): return tuple(tuple(functools.reduce(add,(mul(A[i][k],B[k][j]) for k in range(3))) for j in range(3)) for i in range(3))
S={x:gen(i) for i,x in enumerate('abc')};E=tuple(tuple(I if r==c else O for c in range(3)) for r in range(3))
@functools.lru_cache(None)
def el(w): return E if not w else mm(el(w[:-1]),S[w[-1]])
assert el('ababab')==E==el('ac'*5)==el('bc'*5)!=el('ac') and el('abac'*3)!=E
def dihed(x,y):
    r=['']; seen={E}
    for w in r:
        for g in (x,y):
            if el(w+g) not in seen: seen.add(el(w+g)); r.append(w+g)
    return r
D=dihed('b','c');AB=dihed('a','b');AC=dihed('a','c');assert (len(D),len(AB),len(AC))==(10,6,10)
nm={el(d):d for d in D}
dm=lambda *x:nm[el(''.join(x))]; di=lambda x:nm[el(x[::-1])]
def canon(y):
    y=tuple(y);z=tuple(di(x) for x in y[::-1]);n=len(y)
    return min(min(y[i:]+y[:i],z[i:]+z[:i]) for i in range(n))
word=lambda y:''.join('a'+x for x in y)
T={}
for r in (2,3,4):
    T[r]=sorted({canon(y) for y in itertools.product([d for d in D if d not in('','b')],repeat=r) if len(word(y))%2==0})
    assert all(el(word(y))!=E for y in T[r])
tau=set();
for n in range(-12,13): tau.add(el('abac'*n if n>=0 else 'caba'*-n))
P={}
for al in('','a'):
  for be in('','a'):
    for y in D:
      for z in D:
        for h in AB+AC:
          w=al+y+h+z+be
          if len(w)%2==0 and el(w) not in tau: P.setdefault(el(w),w); 
          if len(w)<len(P.get(el(w),w)): P[el(w)]=w
par={k:k for k in P}
def f(x):
    while par[x]!=x:x=par[x]
    return x
for k,w in P.items():
    for v in (w[::-1],'c'+w+'c','aba'+w+'aba'):
        if el(v) in par: par[f(el(v))]=f(k)
orb={}
for k in P: orb.setdefault(f(k),[]).append(P[k])
print('T sizes',[len(T[r]) for r in(2,3,4)],'P',len(P),'orbits',len(orb))
reps=[min(o,key=lambda w:(len(w),w)) for o in orb.values()]
rel=lambda p:['c'+p+'c'+p,'aba'+p+'aba'+p]
if __name__=='__main__':
    named={'W1':'abcbcacbca','W2':'bcbacacabcbc','W3':'abcbacabca','W4':'bcbacabcbc'}
    lab={}
    for n,p in named.items():
        i=[j for j,o in enumerate(orb.values()) if f(el(p))==f(el(o[0]))]; lab[i[0]]=n; reps[i[0]]=p
    with open('single.txt','w') as g:
        for r in(2,3,4):
            for y in T[r]: g.write(f'T{r} {word(y)}\n')
        for i,p in enumerate(reps): g.write(f'{lab.get(i,"W")} {" ".join(rel(p))}\n')
    # positions on the loop of the W3, W4 orbits
    for n in('W3','W4'):
        kinds=set(); s={el(w) for w in orb[f(el(named[n]))]}
        for al in('','a'):
          for be in('','a'):
            for y in D:
              for z in D:
                for nam,H in(('equal',['']),('triple',AB),('pentagon',AC)):
                  for h in H:
                    if el(al+y+h+z+be) in s: kinds.add(({'':'x','a':'y'}[al]+{'':'x','a':'y'}[be],nam))
        print(n,kinds)
