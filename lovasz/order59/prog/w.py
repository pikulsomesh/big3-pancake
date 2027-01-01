from lib import *
from collections import Counter
l,m,lim=map(int,sys.argv[1:4])
o=subprocess.run(['./so',str(l),str(m),'W'],capture_output=True,text=True).stdout.split('\n')[:-1]
open(f'W_{l}_{m}.words','w').write('\n'.join(o)+'\n')
W=[x.split()[0] for x in o];v=ex(l,m,[(w,rels([w])) for w in W],lim)
print(l,m,len(W),Counter(x[:4] for x in v.values()));f=open(f'W_{l}_{m}.v','w')
for w in W:f.write(w+'\t'+v[w]+'\n')
