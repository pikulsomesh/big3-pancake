from lib import *
import states
l,m=map(int,sys.argv[1:3]);J={}
def add(n,R):J.setdefault(';'.join(sorted(set(r for r in R if r))),n)
sp=lambda x:x.rstrip('\n').split('\t')
for x in open(f'W_{l}_{m}.v'):
    y=sp(x)
    if y[1][:4]=='fini':add('W1:'+y[0],rels([y[0]]))
for x in open(f'W_{m}_{l}.v'):
    y=sp(x)
    if y[1][:4]=='fini':add('W2:'+y[0],[sw(r) for r in rels([y[0]])])
_,_,v=states.load(l,m)
for n,x in v.items():
    if x[:4]=='fini':add('P'+n,rels([(w[2:] if w[0]=='1' else sw(w[2:])) for w in n.split('&')]))
for f,s in((f'T_{l}_{m}_3',0),(f'T_{l}_{m}_4',0),(f'O_{l}_{m}',0),(f'P_{l}_{m}',0),(f'T_{m}_{l}_3',1),(f'T_{m}_{l}_4',1)):
    for x in open(f+'.out'):
        y=sp(x)
        if len(y)>2 and y[2][:4]=='fini':R=[r for r in y[0].split('&')];add(('T' if not s else 'T2')+y[0],[sw(r) for r in R] if s else R)
for x in open(f'M1fin_{l}_{m}.in'):n,r=x.rstrip('\n').split('|');add(n.replace('&',','),r.split(';'))
if (l,m)==(5,9):
    base=rels(['abcbcbcbcacbcbcbca'])+[sw(r) for r in rels(['abcbcacbca'])]
    T=[x.split('\t')[1] for x in open('O_5_9.out') if x.rstrip().endswith('open')]
    for n,x in ex(5,9,[(t,base+[t]) for t in T],1000000).items():
        if x[:4]=='fini':add('L'+n,base+[n])
    C=['abcbcbabcbcbcbabcbcbcbcbabcbcbcb','abcabcbcbcbabcabcbcbcb','abcbcabcbcbcbabcbcabcbcbcb','abcbabcbcbcbabcbcbcbcbcbabcbcbcb','abcbcbcbabcbcbcbcabcbcbcbabcbcbcbc']
    for w in('bcbcacabcbcb','abcbcacbca'):add('C2'+w,C+[sw(r) for r in rels([w])])
open(f'finite_{l}_{m}.in','w').write(''.join(n+'|'+r+'\n' for r,n in J.items()));print(len(J))
