# all "excluded" verdicts and all links that the proof for (l,m) uses, written as input for the second program
from link import *
l,m=map(int,sys.argv[1:3]);E={1:{},2:{}};PR={1:[],2:[]};sp=lambda x:x.rstrip('\n').split('\t');W1,W2,v=load(l,m)
def add(s,n,R):E[s].setdefault(';'.join(sorted(set(r for r in R if r))),n)
for s,(a,b) in((1,(l,m)),(2,(m,l))):
    for x in open(f'W_{a}_{b}.v'):
        y=sp(x)
        if y[1][:4]=='excl':add(s,'W:'+y[0],rels([y[0]]))
    for f in(f'T_{a}_{b}_3',f'T_{a}_{b}_4',f'O_{a}_{b}',f'P_{a}_{b}'):
        for x in open(f+'.out'):
            y=sp(x)
            if len(y)>2 and y[2][:4]=='excl':add(s,'T:'+y[0].replace('&',','),y[0].split('&'))
for n,x in v.items():
    if x[:4]=='excl':add(1,'P:'+n,rels([(w[2:] if w[0]=='1' else sw(w[2:])) for w in n.split('&')]))
sd={1:Side(l,m,W1),2:Side(m,l,W2)}
def link(s,own,oth,fr,to,h,w,u,ex_=()):
    P=list(own)+[sw(q) for q in oth];R=rels(P)+list(ex_);D=sd[s].D
    for word in(w,u):
        k=[i+1 for i,c in enumerate(word) if c=='a'][1 if word[0]=='a' else 0:]
        for i in k[1:]:
            g=word[:i]
            for d in D:
                q=red(g+d)
                if len(q)%2:q=red(q+'a')
                add(s,'L:'+'/'.join(P)+':'+q,R+[r for r in rl(q)+[com(q,p) for p in P] if r])
    z=''
    for g,e in h.items():
        t='abac' if g=='t' else (sw(g[1:]) if g[0]=='~' else g);z+=t*e if e>0 else t[::-1]*-e
    PR[s].append((f"{'/'.join(P)}:{fr}->{to}",';'.join(r for r in R if r),[red(w[::-1]+z+u+d) for d in D]+[red(u[::-1]+z+w+d) for d in D]))
f=lambda q:q
for x in open(f'links_{l}_{m}.in'):
    y=x.rstrip('\n').split('|');link(int(y[0]),y[1].split(';'),[q for q in y[2].split(';') if q],y[3],y[4],eval(y[5]),y[6],y[7])
if os.path.exists(f'linksT_{l}_{m}.in'):
    for x in open(f'linksT_{l}_{m}.in'):
        y=x.rstrip('\n').split('|');s=int(y[0]);link(s,[y[1]],[y[2]],y[4],y[5],eval(y[6]),y[7],y[8],[y[3] if s==1 else sw(y[3])])
for s in(1,2):
    open(f'ck_{l}_{m}_{s}.in','w').write(''.join(f'{n}|{r}\n' for r,n in E[s].items()))
    open(f'pr_{l}_{m}_{s}.in','w').write(''.join(f'{n}#{i}|{r}|{w}\n' for i,(n,r,W) in enumerate(PR[s]) for w in W if len(w)%2==0))
    print(s,len(E[s]),len(PR[s]))
