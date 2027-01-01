from states59 import *
v={x.split('|')[0]:x.strip().split('|')[1] for x in open('pv2')}
c=collections.Counter((k[0],r.split()[0]) for k,r in v.items());print(c)
pr=lambda a,b:(v.get(f'2:{a}&2:{b}') or v.get(f'2:{b}&2:{a}'))
a5={}
for F in('pv1_0','pv1_1','pv1_2'):
    for x in open(F):
        n,r=x.rstrip('\n').split('|');a5[n]=r
au={x[0]:x[1] for f in('WP_5_9.v','WPX_5_9.v') for x in RD(f)}
for x in RD('P_5_9.out'):au['T:'+x[0]]=x[2]
C=collections.Counter((n.split(':')[0]+n[n.index('&')+1:][0] if n[0]!='T' else 'T',au[n][:4],a5[n].split()[0]) for n in a5);[print(k,C[k]) for k in sorted(C)]
for n in a5:
    p,q=au[n][:4],a5[n][:4]
    if p!=q and n[0]!='T' or (p!=q and p!='open' and q!='open' and p!='excl'):print('DIFF',n,'|',au[n],'|',a5[n])
print('side-2 pairs open/finite with (9,5) but closed with (5,9):')
for n,r in v.items():
    if n[0]=='2' and r[:4]!='excl' and au[n][:4]!='open':print(n,r,'|',au[n])
bad1=[p for p in W2 if why(B,fs([p]),fs(),LK['2'],0)]
for name,ok in(('open only',lambda a,b:pr(a,b)[:4]=='open'),('open and finite',lambda a,b:pr(a,b)[:4]!='excl')):
    c2=cl(W2,ok);bad=[T for T in c2 if why(B,T,fs(),LK['2'],0)];print(name,'sets',len(c2),'bad',len(bad),'bad without one of the',len(bad1),':',[(sorted(T),why(B,T,fs(),LK['2'],0)) for T in bad if not T&set(bad1)][:20])
