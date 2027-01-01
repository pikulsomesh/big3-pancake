from states59 import *
v={x[0]:x[1] for f in('WP_5_9.v','WPX_5_9.v') for x in RD(f)}
mine={}
for F in('pv1_0','pv1_1','pv1_2'):
    for x in open(F):
        n,r=x.rstrip('\n').split('|');mine[n]=r
shut=lambda n:v[n][:4] in('excl','fini')
pr=lambda i,a,b:shut(f'{i}:{a}&{i}:{b}') if f'{i}:{a}&{i}:{b}' in v else shut(f'{i}:{b}&{i}:{a}')
C1=cl(W1,lambda a,b:not pr(1,a,b));C2=cl(W2,lambda a,b:not pr(2,a,b));print('sets',len(C1),len(C2))
b1=[S for S in C1 if why(A,S,fs(),LK['1'],1)];b2=[S for S in C2 if why(B,S,fs(),LK['2'],0)];print('not usable alone',len(b1),len(b2))
F=[]
for S in b1:
    for T in b2:
        if any(shut(f'1:{a}&2:{b}') for a in S for b in T):continue
        x,y=why(A,S,T,LK['1'],1),why(B,T,S,LK['2'],0)
        if x and y:F.append((sorted(S),sorted(T),x,y))
print('failing',len(F))
for x in F:print(x)
# extra relations
from collections import defaultdict
LT=defaultdict(list)
for x in open(D0+'linksT_5_9.in'):
    y=x.rstrip('\n').split('|');LT[y[0],(y[1],y[2]) if y[0]=='1' else (y[2],y[1]),y[3]].append((fs([y[1]]),fs([y[2]]),f(y[4]),f(y[5]),eval(y[6])))
for S,T,_,_ in F:
    for (sd,(p,q),t) in LT:
        if p in S and q in T:print(S,T,t,sd,repr(why(A,fs(S),fs(T),LK['1']+LT['1',(p,q),t],1) if sd=='1' else why(B,fs(T),fs(S),LK['2']+LT['2',(p,q),t],0)))
# 7a: side 2 alone
c2=cl(W2,lambda a,b:not pr(2,a,b));bad=[T for T in c2 if why(B,T,fs(),LK['2'],0)];mn=[T for T in bad if not any(U<T for U in bad)];print('side 2 alone bad',len(bad),'minimal',[sorted(x) for x in mn])
