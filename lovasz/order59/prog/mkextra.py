# (5,9): the exclusions of the extra-relation steps, as input for the second program. ckX: D of order 9 ; ckY: D of order 5 (overlap cases)
from link import *
W1,W2,v=load(5,9);X=[];Y=[]
T=[x.split('\t')[1] for x in open('O_5_9.out') if x.rstrip().endswith('open')]
for P,Q in(('abcbcbcbcacbcbcbca','abcbcacbca'),('abcbcbacacabcbca','bcbacacacabcbc')):
    b=rels([P])+[sw(r) for r in rels([Q])]
    X+=[(f'{P}/{Q}+{t}',b+[t]) for t in T]
C=['abcbcbabcbcbcbabcbcbcbcbabcbcbcb','abcabcbcbcbabcabcbcbcb','abcbcabcbcbcbabcbcabcbcbcb','abcbabcbcbcbabcbcbcbcbcbabcbcbcb','abcbcbcbabcbcbcbcabcbcbcbabcbcbcbc']
X+=[('five+'+w,C+[sw(r) for r in rels([w])]) for w in W2]
BAD=['bacacacabc','abacacacac','abcbacacacacabca','bcbcacabcbcb','bcbacacacacabcbc','abcbcabacbca','abcbacacabca','abcbcacbca','abcbacacacabca','bcbacacacabcbc','abcaca','bcbcacacabcbcb']
for t in('abcbcbcabcbcbc','abcbcbcbabcbcbcb','abcbcbcabcbcbcbcbcbc','abcbcbcbcbcbcbabcbcbcbcbcbcb'):Y+=[(t+'/'+w,[sw(t)]+rels([w])) for w in BAD]
for f,L in(('ckX',X),('ckY',Y)):open(f+'.in','w').write(''.join(n+'|'+';'.join(r for r in R if r)+'\n' for n,R in L))
o=ex(5,9,X,3000000);p=ex(9,5,Y,3000000);open('ckX.first','w').write(''.join(n+'\t'+o[n]+'\n' for n,_ in X));open('ckY.first','w').write(''.join(n+'\t'+p[n]+'\n' for n,_ in Y))
