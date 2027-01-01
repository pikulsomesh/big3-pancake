# overlap of the order-9 side (T2) together with W relations of the order-5 side
import sys;sys.argv=['x','5','9']
from link import *
W1,W2,v=load(5,9);T=[x.split('\t')[0] for x in open('T_5_9_2.out') if x.rstrip().endswith('open') and x[0]=='a']
LK=[]
for x in open('links_5_9.in'):
    y=x.rstrip('\n').split('|')
    if y[0]=='2':f=lambda q:(q[0],int(q[1:]));LK.append((tuple(y[1].split(';')),tuple(q for q in y[2].split(';') if q),f(y[3]),f(y[4]),eval(y[5])))
B=Side(9,5,W2);bad=[w for w in W2 if verdict(B,(w,),(),LK,0)!='ok'];print('side 2 alone not usable:',len(bad),bad)
# overlap verdicts are what we assume here, so use the plain enumeration: finite or open, checked by orders only
ok=lambda S:verdict(B,S,(),LK,0)=='ok'
shut=lambda n:v[n].startswith('excl') or v[n].startswith('fini')
C2=cliques(W2,lambda a,b:not v[f'2:{a}&2:{b}'].startswith('excl'));mn=[]
for S in sorted(C2,key=len):
    if S and not ok(S) and not any(set(x)<=set(S) for x in mn):mn.append(S)
print('minimal sets not usable',len(mn),mn)
T=[x.split('\t')[0] for x in open('T_5_9_2.out') if x[0]=='a' and ('open' in x or 'overlap' in x)]
L=[(t+'/'+'+'.join(S),[t]+[sw(r) for r in rels(S)]) for t in T for S in mn]
# D = the order-5 side: exchange a and b, so that 'overlap' refers to the order-5 side only
o=ex(9,5,[(n,[sw(r) for r in R]) for n,R in L],3000000)
from collections import Counter
print(Counter(x for x in o.values()));print([(n,x) for n,x in o.items() if x[:4]!='excl'])
open('ovl.in','w').write(''.join(n.replace('|','')+'|'+';'.join(sw(r) for r in R)+'\n' for n,R in L if o[n][:4]!='excl')+''.join(f"{t}|{sw(t)}\n" for t in ('abcbcbabcbcb','abcbcbcbcbcbabcbcbcbcbcb')))
