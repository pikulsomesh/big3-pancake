# make3.py: writes in/links3.in, link3_prove.in, link3_points.in, partner.in (run in the folder order77, BIN = folder of R)
import sys,os;OUT=os.path.dirname(os.path.abspath(__file__))+'/in/';sys.path.insert(0,OUT+'..');from lib3 import *

D=['bc'*i+b for i in range(7) for b in('','b')]
w1='abcbcbcbcbabcbcbcbcbcbcbabcbcbcbcbcbcbabcbcbabcbcbcbcbcbcba';w2='abcbcbcbcbcabcbcbcbcabcbcbcbcbcbcbabcbcbcbcbcbcba'
def prove(P,ws,lim=20000000):
    o=subprocess.run([os.environ.get('BIN','.')+'/R','7','7','PROVE',str(lim)],input=f"x|{';'.join(rels(P))}|{';'.join(ws)}\n",capture_output=True,text=True).stdout.split('\n');return [y.endswith('rows') for y in o[:len(ws)]]
p4=EX[3][0];P=[p4,sw(p4)];c=[red(w1+d+w2[::-1]+p4[::-1]) for d in D];e=[d for d,x in zip(D,c) if len(x)%2==0];r=prove(P,[x for x in c if len(x)%2==0]);print('pair 4 middle',[d for d,k in zip(e,r) if k])
mid=[d for d,k in zip(e,r) if k][0];full=red(w1+mid+w2[::-1])
w4=red(w1+mid+w2[len('abcbcbcbcbca'):][::-1]);w4=w4[:w4.rindex('a')+1];print(w4)
N=[(0,0,'y1','x5',(0,1,0),'abcbabcbcabcbcbcbcbcba'),(1,0,'y3','y1',(0,0,0),'abcbcbcbabcbcabcbcbcbcbcbcbabcbcbabcbca'),(1,1,'y1','x2',(1,0,0),'abcabcbcbcabcbcbcbcbabcbcbcbcbcbcba'),
(5,0,'y1','x2',(1,0,0),'abcabcbcbcabcbcbcbcbabcbcbcbcbcbcba'),(3,0,'y4','y5',(0,1,0),w4),(5,0,'y3','y1',(-1,0,0),'abcbcbcbabcbcbcbcbabcbcbcbcbcbcbabcbcbcabcbcbcbcbcabcbcbcbcbcbcba')]
L=[];pts=[];pr=[];seen=set()
for i,s,fr,to,(e,j,j2),w in N:
    p,q=EX[i]
    if s:p,q=q,p
    P=[p,sw(q)];z=pw(t,e)+pw(p,j)+pw(sw(q),j2);nm=f'{p} & 2:{q}';c=[]
    for d1 in D:
        for d2 in('bc'*int(to[1]),'bc'*int(to[1])+'b'):
            x=red(w+d1+'a'+d2[::-1]+('a' if to[0]=='y' else '')+z[::-1])
            if len(x)%2==0:c.append((x,d1,d2))
    g=[c[k] for k,y in enumerate(prove(P,[x[0] for x in c])) if y];print(nm,fr,to,g and g[0][1:],flush=True)
    x,d1,d2=g[0];L.append(f"{nm}|{';'.join(P)}|{fr}|{to}|{e},{j},{j2}|{w}|{d1}|{d2}");pr.append(f"{nm}|{';'.join(rels(P))}|{x}")
    ix=[k for k,ch in enumerate(w) if ch=='a' and k>0]
    pre=[w[:k+1] for k in ix[1:-1]]
    if i==3:pre=[u[:k+1] for u in(w1,w2) for k,ch in enumerate(u) if ch=='a' and k>0 and 'a' in u[1:k]]   # the second half of the path is p*w2 read backwards
    for v_ in pre:
        for d in D:
            g_=red(v_+d);g_=g_ if len(g_)%2==0 else red(g_+'a');pts.append(f"{nm}: {v_} D in Z, {g_}|{';'.join(rels(P))};{';'.join(rl(g_))};{com(g_,P[0])};{com(g_,P[1])}")
part=[]
for i,s,d in((0,0,'bcbcb'),(1,0,'bcbc'),(1,1,'bcbcbcb'),(5,0,'bcbcbcb'),(6,0,'bcbcbcb'),(6,1,'bcbcbc')):
    p,q=EX[i]
    if s:p,q=q,p
    P=[p,sw(q)]
    for k in range(1,7):
        for b in('','b'):
            for e in D:
                g_=red('a'+d+'a'+'bc'*k+b+'a'+e);g_=g_ if len(g_)%2==0 else red(g_+'a')
                part.append(f"{p} & 2:{q}: partner a{d}a, triple {k}{b}, {g_}|{';'.join(rels(P))};{';'.join(rl(g_))};{com(g_,P[0])};{com(g_,P[1])}")
for f,x in(('links3',L),('link3_prove',pr),('link3_points',pts),('partner',part)):open(OUT+f+'.in','w').write('\n'.join(x)+'\n')
print(len(pts),len(part))
