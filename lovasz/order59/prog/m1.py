# m1.py l m rows: condition (M1) for every single W relation of side 1 with one dropped triple per power of t
from link import *
l,m,lim=map(int,sys.argv[1:4]);W1,W2,v=load(l,m);A=Side(l,m,W1);J=[];st={}
for w in W1:
    X=A.analyse((w,))
    if isinstance(X,str) or len(X[3])!=2:continue
    z,i=X[3][0];g=('a' if z=='y' else '')+A.D[i]+'a'
    for d in A.D:
        if d in('','b'):continue
        for e in A.D:
            q=red(g+d+'a'+e)
            if len(q)%2:q=red(q+'a')
            J.append((f'{w}&{d}&{e}',rels([w])+rels([q])+[com(w,q)]))
o=ex(l,m,[(n,[r for r in R if r]) for n,R in J],lim)
from collections import Counter
print(len(J),Counter(x[:4] for x in o.values()))
for n,x in o.items():
    if x[:4]!='excl':w,d,e=n.split('&');st.setdefault(w,{}).setdefault(min(d,red(d+'b')) if 0 else d,[]).append((e,x))
for w in st:print(w,{d:[y[1][:18] for y in x] for d,x in st[w].items()})
open(f'M1_{l}_{m}.v','w').write(''.join(f'{n}\t{x}\n' for n,x in o.items()))
