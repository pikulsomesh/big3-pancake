# WW (both sides) and cross for (l,m): side 1 = D order m, faces l ; side 2 words are given in side-2 letters (a,b exchanged)
from lib import *
import itertools
from collections import Counter
l,m,lim=map(int,sys.argv[1:4])
op=lambda x,y:[w.split('\t')[0] for w in open(f'W_{x}_{y}.v') if w.rstrip().endswith('open')]
W1,W2=op(l,m),op(m,l)
L=[(f'1:{a}&1:{b}',rels([a,b])) for a,b in itertools.combinations(W1,2)]+[(f'2:{a}&2:{b}',rels([sw(a),sw(b)])) for a,b in itertools.combinations(W2,2)]+[(f'1:{a}&2:{b}',rels([a,sw(b)])) for a in W1 for b in W2]
v=ex(l,m,L,lim);print(len(L),Counter((n[0]+n[n.index('&')+1],x[:4]) for n,x in v.items()))
open(f'WP_{l}_{m}.v','w').write(''.join(n+'\t'+x+'\n' for n,x in v.items()))
