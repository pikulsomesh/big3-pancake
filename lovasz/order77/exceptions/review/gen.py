import sys;sys.argv=['x','77']
from l77 import *
E='../'
w='abacac'*2
J=[]
six={x.split('\t')[0]:x.rstrip('\n').split('\t')[2] for x in open(E+'out/six_T.tsv') if x[0]!='#'}
six={canon(ypart(k)):v for k,v in six.items()}
assert set(six)=={y for r in(3,4) for y in T[r]};print('six_T list same')
for r in(3,4):
    for y in T[r]:J.append((f'S{r}:{word(y)}',[w,word(y)],six[y]))
for y in T[2]:J.append((f'S2:{word(y)}',[w,word(y)],'finite'))
for x in open(E+'in/triples.in'):
    n,_=x.split('|');p,q=n.split(' & 2:');J.append(('TR:'+n.replace(' ',''),rels(p.split(' + ')+[sw(q)]),[r.rstrip('\n').split('\t')[2] for r in open(E+'out/triples.tsv') if r.split('\t')[0]==n][0]))
pw=lambda w,i:w*i if i>=0 else inv(w)*-i
LK=[];n0=len(J);lp=open('prove2.txt','w');base=['ababab','ac'*l,'bc'*m]
for ln in open(E+'in/links2.in'):
    nam,p,fr,to,v,W,d1,d2=ln.rstrip('\n').split('|');p=p.split(';');v=list(map(int,v.split(',')))
    a,b=nam.split(' & 2:');assert p==[a,sw(b)]
    z=pw('abac',v[0])+pw(p[0],v[1])+pw(p[1],v[2]);R=rels(p);t=W+d1+'a'+inv(d2)+('a' if to[0]=='y' else '')+inv(z)
    lp.write(' '.join(base+R)+' ; '+' '.join(t[k:]+t[:k] for k in range(len(t)))+'\n')
    LK.append((p,fr,to,v,W,d1,d2));pos=[i for i,ch in enumerate(W) if ch=='a' and i>0];assert W[-1]=='a'
    for s in pos[1:-1]:
        for d in D:
            g=W[:s+1]+d;g+='a'*(len(g)%2);J.append((f'L:{a}:{W[:s+1]}:{d or 1}',R+rel(g),'excluded'))
print(len(J)-n0,'link points')
q=lambda r:'['+','.join('"%s"'%x for x in r)+']'
J=[(a,b,c) for a,b,c in J if c!='open']
for i in range(3):open(f'j{i}.g','w').write('jobs:=[\n'+',\n'.join('["%s","%s",%s]'%(a,v.split(':')[0].split(',')[0].split()[0],q(r)) for a,r,v in J[i::3])+'];;\n')
import pickle;pickle.dump(LK,open('lk2.pkl','wb'));print(len(J))
