# side with |ac|=9, |bc|=5 (D of order 5), W relation abcaca, and the overlap relation of the order-9 side: condition (M1), and no triangle of three different triples (T3)
from link import *
R=rels(['abcaca'])+[sw('abcbcbcabcbcbc')];A=Side(9,5,('abcaca',));X=A.analyse(('abcaca',));print('dropped exits',[a+A.D[b] for a,b in X[3]])
z,i=X[3][0];g=('a' if z=='y' else '')+A.D[i]+'a';J=[]
for d in A.D:
    if d in('','b'):continue
    for e in A.D:
        q=red(g+d+'a'+e);q=red(q+'a') if len(q)%2 else q
        J.append((d+'&'+e,[r for r in R+rels([q])+[com('abcaca',q)] if r]))
o=ex(9,5,J,20000000)
from collections import Counter
print(Counter(o.values()),[(n,x) for n,x in o.items() if x[:4]!='excl'])
T=[x.split('\t')[0] for f in('T_9_5_3.out','O_9_5.out') for x in open(f) if '\t' in x and 'excl' not in x and x.split('\t')[0].count('a')==3]
o=ex(9,5,[(t,R+[t]) for t in T],20000000);print(o)
open('ovlck.in','w').write(''.join(f"{n}|{';'.join(r)}\n" for n,r in J+[(t,R+[t]) for t in T]))
