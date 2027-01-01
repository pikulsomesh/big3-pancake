# joint tests for (M1): both other points of one triple at w in Z. If open: with every T3/T4 relation of the side (Theorem A of SMALL_M: one of them holds)
from link import *
from collections import defaultdict,Counter
l,m=map(int,sys.argv[1:3]);W1,W2,v=load(l,m);A=Side(l,m,W1);O=defaultdict(lambda:defaultdict(list));FN=[]
for x in open(f'M1_{l}_{m}.v'):
    n,y=x.rstrip('\n').split('\t')
    if y[:4]=='excl':continue
    w,d,e=n.split('&');O[w][min(A.D.index(d),A.mb[A.D.index(d)])].append((d,e,y))
def q_(w,d,e):
    X=A.analyse((w,));z,i=X[3][0];q=red(('a' if z=='y' else '')+A.D[i]+'a'+d+'a'+e);return red(q+'a') if len(q)%2 else q
J=[]
for w in O:
    op={i:[t for t in L if t[2]=='open'] for i,L in O[w].items()};nt=sum(1 for L in op.values() if L);print(w,'triples at w that may meet Z:',nt,'of',m-1)
    for i,L in O[w].items():
        for d,e,y in L:
            if y!='open':FN.append((f'M1:{w}&{d}&{e}',[r for r in rels([w])+rels([q_(w,d,e)])+[com(w,q_(w,d,e))] if r]))
        for a in op[i]:
            for b in op[i]:
                if a[0]<b[0]:J.append((f'{w}&{a[0]}&{a[1]}&{b[0]}&{b[1]}',rels([w,q_(w,*a[:2]),q_(w,*b[:2])])))
o=ex(l,m,J,1000000);R=dict(J);op=[n for n in o if o[n]=='open'];print('joint',Counter(x[:4] for x in o.values()),op)
FN+=[(n,R[n]) for n in o if o[n][:4]=='fini']
T=[x.split('|')[0] for x in open(f'R_{l}_{m}.in')]
K=[(n+'+'+t,R[n]+[t]) for n in op for t in T];o2=ex(l,m,K,300000);R=dict(K);c=[n for n in o2 if o2[n]=='open'];print('with T',Counter(x[:4] for x in o2.values()));o3=ex(l,m,[(n,R[n]) for n in c],20000000);o2.update(o3);print('still open',[n for n in o2 if o2[n]=='open'])
FN+=[(n,R[n]) for n in o2 if o2[n][:4]=='fini']
open(f'M1fin_{l}_{m}.in','w').write(''.join(f"{n}|{';'.join(r)}\n" for n,r in FN));print('finite',len(FN))
