import sys,subprocess,itertools
from concurrent.futures import ThreadPoolExecutor
l,m,lim=sys.argv[1:4]
R=[x.split('|')[0] for x in open(f'R_{l}_{m}.in')]
P=[f'{a}&{b}|{a};{b}' for a,b in itertools.combinations(R,2)]
def run(L):
    return subprocess.run(['./so',l,m,'EXCL',lim],input='\n'.join(L)+'\n',capture_output=True,text=True).stdout
with ThreadPoolExecutor(2) as ex:out=list(ex.map(run,[P[i::2] for i in range(2)]))
open(f'P_{l}_{m}.out','w').write(''.join(out))
v={}
for x in ''.join(out).split('\n'):
    if x and x[0]!='#':y=x.split('\t');v[y[0]]=y[2]
from collections import Counter
print(len(R),len(P),Counter(z[:4] for z in v.values()))
