import sys;sys.argv=['x','77']
from l77 import *
L='../'
def red(w):
    s=[]
    for c in w:
        if s and s[-1]==c:s.pop()
        else:s.append(c)
    return ''.join(s)
pw=lambda w,i:w*i if i>=0 else inv(w)*-i
J=[];lp=open('prove3.txt','w');base=['ababab','ac'*l,'bc'*m];LK=[]
for ln in open(L+'in/links3.in'):
    nam,p,fr,to,v,W,d1,d2=ln.rstrip('\n').split('|');p=p.split(';');v=list(map(int,v.split(',')));a,b=nam.split(' & 2:');assert p==[a,sw(b)]
    R=rels(p);z=pw('abac',v[0])+pw(p[0],v[1])+pw(p[1],v[2]);t=red(W+d1+'a'+inv(d2)+('a' if to[0]=='y' else '')+inv(z))
    lp.write(' '.join(base+R)+' ; '+' '.join(t[k:]+t[:k] for k in range(len(t)))+'\n');LK.append((p,fr,to,v,W,d1,d2))
    P=[W[:i+1] for i,c in enumerate(W) if c=='a' and i>0][1:-1]
    if to=='y5' and fr=='y4':      # pair 4: first half from the start, second half read backwards from the end: W = w1*mid*w2^-1, z = p
        w1='abcbcbcbcbabcbcbcbcbcbcbabcbcbcbcbcbcbabcbcbabcbcbcbcbcbcba';w2='abcbcbcbcbcabcbcbcbcabcbcbcbcbcbcbabcbcbcbcbcbcba'
        assert W.startswith(w1);mid=[d for d in D if red(w1+d+inv(w2)+inv(z))in[t[k:]+t[:k] for k in range(len(t))]];print('mid',mid)
        # points on W after w1: w1*mid*(tail of w2)^-1 = z*(prefix of w2)
        tail=[red(W[:i+1]) for i,c in enumerate(W) if c=='a' and i>=len(w1)];print('points after w1:',len(tail),'prefixes of w2',w2.count('a')-1)
        P=[w[:i+1] for w in(w1,w2) for i,c in enumerate(w) if c=='a' and i>0];P=[x for x in P ]
    for x in P:
        for d in D:
            g=x+d;g+='a'*(len(g)%2);J.append((f'L:{nam.replace(" ","")}:{fr}{to}:{x}:{d or 1}',R+rel(g),'excluded'))
nl=len(J)
for a,b,d in(('abcbcacbca','abcbcacbca','bcbcb'),('abcbcbabcbca','abcbcbcacbcbca','bcbc'),('abcbcbcacbcbca','abcbcbacacacabcbca','bcbcbcb'),('abcbcbcbabcbcbca','abcbcbcacbcbca','bcbcbc'),):
    R=rels([a,sw(b)])
    for i in range(1,7):
        for s in('','b'):
            for e in D:
                g='a'+d+'a'+'bc'*i+s+'a'+e;g+='a'*(len(g)%2);J.append((f'W:{a}&2:{b}:{i}{s}:{e or 1}',R+rel(g),'excluded'))
print(nl,'link points',len(J)-nl,'partner points')
q=lambda r:'['+','.join('"%s"'%x for x in r)+']'
for i in range(3):open(f'k{i}.g','w').write('l:=7;;m:=7;;MX:=3000000;;\nRead("head.g");\njobs:=[\n'+',\n'.join('["%s","%s",%s]'%(a,v,q(r)) for a,r,v in J[i::3])+'];;\n'+open('run.g').read())
import pickle;pickle.dump(LK,open('lk3.pkl','wb'))
