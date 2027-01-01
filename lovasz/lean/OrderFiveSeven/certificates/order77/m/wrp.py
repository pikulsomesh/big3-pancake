# writes Checked/Pair*.lean
from wrh import *
D=pickle.load(open('m/pp.pkl','rb')); D.update(pickle.load(open('m/pp2.pkl','rb')))
import glob
for f in glob.glob(OFS+'Checked/Pair[0-9]*.lean'): os.remove(f)
for f in glob.glob('m/big_*_*_*.txt'):
    k,l,o=map(int,f[:-4].split('_')[1:]); z=ct.co(open(f).read().strip())
    if D.get((k,l)) is None or len(z)<len(D[k,l]): D[k,l]=z
it=lambda k:(A[k][0],LI[R1.index(A[k][1])])
D={k:v for k,v in D.items() if v and not set(k)&{11,21,40}}
big=sorted(D,key=lambda k:len(D[k]))
import sys
json.dump(sorted(D),open('m/pairs.json','w'))
n,nm=rows([((it(k),it(l)),D[k,l]) for k,l in big],'Pair','pairsOk','A word is a power of `t` and a relation holds on each side: certificates that this is impossible.','((ℕ × ℕ) × (ℕ × ℕ))',lim=1700000)
json.dump(nm,open('m/pairn.json','w')); print(n,len(nm),len(D))
