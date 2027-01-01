import sys;sys.argv=['x','59']
from l59 import *
rows=lambda f:[x.rstrip('\n').split('\t') for x in open(DIR+f) if x.strip() and x[0]!='#']
W1=[x[0] for x in rows('W_5_9.v') if x[1].startswith('open')];W2=[x[0] for x in rows('W_9_5.v') if x[1].startswith('open')]
T=[x[1] for x in rows('O_5_9.out') if x[-1].startswith('open')];T2=[x[1] for x in rows('O_9_5.out') if x[-1].startswith('open')];print(len(W1),len(W2),len(T),len(T2))
L=[(f'1:{a}&1:{b}',rels([a,b])) for a,b in itertools.combinations(W1,2)]+[(f'2:{a}&2:{b}',rels([sw(a),sw(b)])) for a,b in itertools.combinations(W2,2)]+[(f'1:{a}&2:{b}',rels([a,sw(b)])) for a in W1 for b in W2]
L+=[(f'T:{a}&{b}',[a,b]) for a,b in itertools.combinations(T,2)]
open('p1.in','w').write(''.join(n+'|'+';'.join(r for r in R if r)+'\n' for n,R in L))
L=[(f'2:{a}&2:{b}',rels([a,b])) for a,b in itertools.combinations(W2,2)]+[(f'T:{a}&{b}',[a,b]) for a,b in itertools.combinations(T2,2)]
open('p2.in','w').write(''.join(n+'|'+';'.join(r for r in R if r)+'\n' for n,R in L))
