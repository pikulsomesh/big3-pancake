"""points of a random (2,3,*)-group in PGL(2,q), as permutations of the points. usage: pgl.py q seed dmin outfile"""
import sys,random
q,seed,dmin=map(int,sys.argv[1:4]); random.seed(seed)
def mob(a,b,c,d):
    P=[]
    for x in range(q+1):
        n,k=(a,c) if x==q else ((a*x+b)%q,(c*x+d)%q)
        P.append(n*pow(k,-1,q)%q if k else q)
    return tuple(P)
def inv():
    while 1:
        a,b,c=[random.randrange(q) for _ in range(3)]
        if (a*a+b*c)%q: return mob(a,b,c,-a%q)
ml=lambda g,k:tuple(k[i] for i in g); e=tuple(range(q+1))
def order(g):
    k,x=1,g
    while x!=e:x=ml(x,g);k+=1
    return k
while 1:
    a,b,c=inv(),inv(),inv()
    if a==b or b==c or a==c or order(ml(a,b))!=3: continue
    m=order(ml(b,c))
    if 2*m<dmin or m%2 or (len(sys.argv)>5 and m!=int(sys.argv[5])): continue
    break
D=[];x=e
for i in range(m): D+=[x,ml(x,c)]; x=ml(x,ml(b,c))
can=lambda g:min(ml(d,g) for d in D)
ix={can(e):0};pts=[can(e)];perm=[[],[],[]]
for g in pts:
    for j,s in enumerate((a,b,c)):
        k=can(ml(g,s))
        if k not in ix: ix[k]=len(pts);pts.append(k)
        perm[j].append(ix[k])
    if len(pts)>1800: print('big',m);sys.exit(1)
open(sys.argv[4],'w').write('%d\n'%len(pts)+'\n'.join(' '.join(map(str,x)) for x in perm)+'\n')
print('q',q,'m',m,'l',order(ml(a,c)),'v',len(pts))
