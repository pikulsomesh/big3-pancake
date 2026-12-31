import sys
l,m=sys.argv[1:3];adj={};R=[x.split('|')[0] for x in open(f'R_{l}_{m}.in')]
for r in R:adj[r]=set()
for x in open(f'P_{l}_{m}.out'):
    if x[0]=='#':continue
    n,_,v=x.rstrip('\n').split('\t')
    if v=='open' or (len(sys.argv)>3 and v[:4]=='fini'):a,b=n.split('&');adj[a].add(b);adj[b].add(a)
C=[]
def bk(r,p,x):
    if not p and not x:C.append(r);return
    u=max(p|x,key=lambda z:len(adj[z]&p))
    for v in list(p-adj[u]):bk(r|{v},p&adj[v],x&adj[v]);p.remove(v);x.add(v)
bk(set(),set(R),set())
from collections import Counter
print('maximal sets',len(C),sorted(Counter(map(len,C)).items()));print('edges',sum(map(len,adj.values()))//2, 'isolated',sum(not a for a in adj.values()))
open(f'S_{l}_{m}.txt','w').write('\n'.join(' & '.join(sorted(c)) for c in C)+'\n')
