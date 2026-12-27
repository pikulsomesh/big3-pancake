# are the finite examples of E3 among the 59 groups of the author?
import gzip
from psl import EX,reps,refl,ev,D
L=gzip.open('../out/cycles.txt.gz','rt').read().strip().split('\n')
R=dict(reps())
def test(nm,p,rels):
    out=[]
    for th in [x for x in range(p) if (x**3+x*x-2*x-1)%p==0]:
        M=refl(R[nm]);ok=lambda w,o=0:all((sum(c*th**k for k,c in enumerate(A[i][j]))-(i==j))%p==0 for A in[ev(w,M)] for i in range(3) for j in range(3))
        if all(ok(w) for w in rels):out.append(th)
    return out
for n,nm,p,N in(('E3.2',(-1,2),13,2184),('E3.9',(-1,2),13,2184),('E3.9',(-1,3),13,2184),('E3.5',(1,1),71,357840)):
    for th in test(nm,p,EX[n]):
        hit=[]
        for i in range(0,len(L),4):
            for sg in(0,1):
                w=[x.translate(str.maketrans('ab','ba')) if sg else x for x in L[i+1].split(';')]
                if int(L[i+2])==N and th in test(nm,p,w):hit.append((L[i],sg))
        print(n,nm,'p',p,'theta',th,'in the 59 groups:',hit[:3])
