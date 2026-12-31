import sys,itertools
SRC=open('l59.py').read();G={}
for K in('59','95'):
    sys.argv=['x',K];g={};exec(SRC,g);G[K]=g
sw=G['59']['sw'];D0='/root/chk/o59/data/';RD=lambda f:[x.rstrip('\n').split('\t') for x in open(D0+f) if x.strip() and x[0]!='#']
def red(w):
    s=[]
    for c in w:
        if s and s[-1]==c:s.pop()
        else:s.append(c)
    return ''.join(s)
rel=lambda p:[r for r in map(red,G['59']['rel'](p)) if r]
rels=lambda P:[r for r in map(red,G['59']['rels'](P)) if r]
pw=lambda w,i:w*i if i>=0 else w[::-1]*-i
J={'59':[],'95':[]};E={'59':[],'95':[]};nl=0
def path(sd,p,q,T,fr,to,h,w1,w2,tag):
    global nl
    nl+=1;K='59' if sd=='1' else '95';g=G[K];D=['bc'*i+b for i in range(g['m']) for b in('','b')]
    P=list(p)+[sw(x) for x in q];R=rels(P)+([T if sd=='1' else sw(T)] if T else [])
    for e,w in((fr,w1),(to,w2)):
        s=('a' if e[0]=='y' else '')+D[int(e[1:])]+'a';assert w.startswith(s) or w==s,(e,w)
        pts=[w[:i+1] for i,c in enumerate(w) if c=='a'];pts=[x for x in pts if len(x)>len(s)]
        for x in pts:
            for d in D:
                y=red(x+d);y+='a'*(len(y)%2);y=red(y);J[K].append((f'L:{tag}:{x}:{d}',R+rel(y)+[r for r in [red(y+z+y[::-1]+z[::-1]) for z in P] if r]))
    z=''.join(pw('abac' if k=='t' else (k if k[0]!='~' else sw(k[1:])),v) for k,v in h.items())
    E[K].append((tag,R,[red(w1[::-1]+z+w2+d) for d in D if (len(w1+w2+d+z))%2==0]))
for i,x in enumerate(open(D0+'links_5_9.in')):
    y=x.rstrip('\n').split('|');path(y[0],[q for q in y[1].split(';') if q],[q for q in y[2].split(';') if q],'',y[3],y[4],eval(y[5]),y[6],y[7],f'{i}')
for i,x in enumerate(open(D0+'linksT_5_9.in')):
    y=x.rstrip('\n').split('|');path(y[0],[y[1]],[y[2]],y[3],y[4],y[5],eval(y[6]),y[7],y[8],f'T{i}')
print('links',nl,len(J['59']),len(J['95']))
# M1 : side 1, eight relations
from states59 import Side,fs,W1,W2
A=Side('59',W1);GOOD='abcbcacbca,abcbcbcbcacbcbcbca,bcbcacbcbc,abcbcbcacbcbca,bcbcbcabacbcbcbc,abcbcbcbcabacbcbcbca,abcbcabacbca,abcbcbcabacbcbca'.split(',')
D=['bc'*i+b for i in range(9) for b in('','b')];nm=0
for p in GOOD:
    free,Ed,arc,drop,seg=A.build(fs([p]))[0];assert drop==2
    w=[e for e in free if e not in arc];print(p,'dropped at',w)
    s=('a' if w[0][0]=='y' else '')+w[0][1]+'a'
    for d in D:
        if d in('','b'):continue
        for e in D:
            y=red(s+d+'a'+e);y+='a'*(len(y)%2);y=red(y);nm+=1;J['59'].append((f'M:{p}:{D.index(d)}:{e}',rels([p])+rel(y)+[r for r in[red(y+p+y[::-1]+p[::-1])] if r]))
T=[x[1] for x in RD('O_5_9.out') if x[-1].startswith('open')]
for P,Q in(('abcbcbcbcacbcbcbca','abcbcacbca'),('abcbcbacacabcbca','bcbacacacabcbc')):
    for t in T:J['59'].append((f'X:{P}/{Q}:{t}',rels([P,sw(Q)])+[t]))
C=['abcbcbabcbcbcbabcbcbcbcbabcbcbcb','abcabcbcbcbabcabcbcbcb','abcbcabcbcbcbabcbcabcbcbcb','abcbabcbcbcbabcbcbcbcbcbabcbcbcb','abcbcbcbabcbcbcbcabcbcbcbabcbcbcbc']
for q in W2:J['59'].append((f'F:{q}',C+rels([sw(q)])))
for K in J:
    print(K,len(J[K]));open(f'x{K}.in','w').write(''.join(n+'|'+';'.join(R)+'\n' for n,R in J[K]))
    open(f'e{K}.in','w').write(''.join(f"{n}|{';'.join(R)}|{w}\n" for n,R,L in E[K] for w in L))
