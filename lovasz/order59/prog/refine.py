# refine.py l m rows : start with the maximal sets of S_l_m.txt; a set that fails the count is enumerated as a whole; excluded or finite -> its subsets with one relation less
from lib import *
import itertools
l,m,lim=map(int,sys.argv[1:4]);todo={tuple(x.strip().split(' & ')) for x in open(f'S_{l}_{m}.txt')}|{('none',)};good=[];nr=0;fin={};openfail=[];last=[];seen=set(todo)
def cnt(L):
    o=[subprocess.Popen(['./count',str(l),str(m)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) for _ in(0,1)]
    with ThreadPoolExecutor(2) as e:r=list(e.map(lambda i:o[i].communicate('\n'.join(' & '.join(x) for x in L[i::2])+'\n')[0] if L[i::2] else '',(0,1)))
    last.extend(y for x in r for y in x.split('\n') if y.startswith('l='));return {tuple(y[5:].split(' & ')) for x in r for y in x.split('\n') if y[:5] in('FAIL|','NEAR|')},{tuple(y[5:].split(' & ')) for x in r for y in x.split('\n') if y.startswith('NEAR|')}
while todo:
    L=sorted(todo);F,NR=cnt(L);nr+=len(NR);good+=[x for x in L if x not in F];F=sorted(F);v=ex(l,m,[(str(i),list(x)) for i,x in enumerate(F) if x not in NR],lim);v.update({str(i):'excluded: neighbours coincide' for i,x in enumerate(F) if x in NR});todo=set()
    for i,x in enumerate(F):
        y=v[str(i)]
        if y=='open':openfail.append(x);continue
        if y[:4]=='fini':fin[x]=y
        for s in itertools.combinations(x,len(x)-1):
            if s not in seen and not any(set(s)<=set(g) for g in good):seen.add(s);todo.add(s)
    print('round:',len(L),'sets, fail',len(F),'open among them',len(openfail),'finite',len(fin),'next',len(todo),'neighbours coincide',nr,flush=True)
print(*last,sep='\n');open(f'SF_{l}_{m}.txt','w').write(''.join(' & '.join(x)+'\n' for x in good));open(f'SFfin_{l}_{m}.txt','w').write(''.join(' & '.join(x)+'\t'+y+'\n' for x,y in fin.items()))
for x in openfail:print('OPEN FAIL',' & '.join(x))
for x,y in fin.items():print('FIN',y,x)
