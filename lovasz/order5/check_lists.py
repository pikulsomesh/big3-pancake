# check_lists.py: second generator for the lists T2, T3, T4 and W (exact arithmetic in Z[phi]); compares with in/*.words
import itertools
def mu(x,y):return (x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
O,I,F=(0,0),(1,0),(0,1);q=[[O,I,F],[I,O,F],[F,F,O]]
def ev(w):                       # matrix, built column by column
    M=[[I if i==j else O for j in range(3)] for i in range(3)]
    for ch in reversed(w):
        i='abc'.index(ch);r=[]
        for j in range(3):
            s=(-M[i][j][0],-M[i][j][1])
            for k in range(3):
                if k!=i:u=mu(q[i][k],M[k][j]);s=(s[0]+u[0],s[1]+u[1])
            r.append(s)
        M[i]=r
    return tuple(map(tuple,M))
D=['bc'*k+b for k in range(5) for b in('','b')];E=ev('');iv={d:next(x for x in D if ev(x+d)==E) for d in D};key={ev(d):d for d in D}
def canon(y):
    z=tuple(iv[d] for d in y[::-1]);return min([y[i:]+y[:i] for i in range(len(y))]+[z[i:]+z[:i] for i in range(len(y))])
for k in 2,3,4:
    S=set()
    for y in itertools.product(D[1:],repeat=k):
        if 'b' in y or (k+sum(map(len,y)))%2:continue
        S.add(canon(y))
    L={canon(tuple(key[ev(d)] for d in x.split()[0].split('a')[1:])) for x in open(f'in/T{k}.words')}
    print(f'T{k}: {len(S)} relations, same list: {S==L}, trivial in the triangle group: {sum(ev("".join("a"+d for d in y))==E for y in S)}')
tau={ev('abac'*n) for n in range(9)}|{ev('caba'*n) for n in range(9)}
H=[('a'+x)*k+e for o,x in((3,'b'),(5,'c')) for k in range(o) for e in('','a')]
P={}
for al,y,h,z,be in itertools.product(('','a'),D,H,D,('','a')):
    w=al+y+h+z+be
    if len(w)%2==0:
        m=ev(w)
        if m not in tau:P.setdefault(m,w)
orb={};n=0
for m in P:
    if m in orb:continue
    st=[m];orb[m]=n
    while st:
        w=P[st.pop()]
        for u in(w[::-1],'c'+w+'c','aba'+w+'aba'):
            e=ev(u)
            if e in P and e not in orb:orb[e]=n;st.append(e)
    n+=1
L=[orb[ev(x.split()[0])] for x in open('in/W.words')]
print(f'W: {len(P)} elements, {n} orbits; the list has one word for each orbit: {sorted(L)==list(range(n))}; bcbcbacacbcb and bcbacacabcbc in one orbit: {orb[ev("bcbcbacacbcb")]==orb[ev("bcbacacabcbc")]}')
