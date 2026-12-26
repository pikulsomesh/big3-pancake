# Usage: python3 forb.py out1.txt ...   (output files of tl)
# For each line "NO LOOP" it lists the minimal words w = s1..sk with a s1 a .. sk a in D = <b,c>,
# and how many words with a letter b avoid all of them, by length. A final 0 proves that no longer path exists.
import re,sys
def run(gens,maxprint=14):
    a,b,c=map(tuple,gens);e=tuple(range(len(a)))
    mul=lambda x,y:tuple(x[i] for i in y)
    D=[e];x=e
    while 1:
        x=mul(x,b);D.append(x);x=mul(x,c)
        if x==e:break
        D.append(x)
    Dl={x:i for i,x in enumerate(D)}
    def name(x):
        i=Dl[x];w=('bc'*len(D))[:i]; w2=('cb'*len(D))[:len(D)-i]; return min(w,w2,key=len) or '1'
    level=[('',a)];pts={'':[0]};forb=[]
    # words s1..sk, element a s1 a ... sk a ; path points D, aD, ...
    pid=lambda g:min(mul(g,d) for d in D)
    cache={}
    def P(g):
        if g not in cache:
            k=pid(g)
            for d in D: cache[mul(g,d)]=k
        return cache[g]
    lev=[('',a,(P(e),P(a)))];k=0
    tot=[]
    while lev and k<40:
        new=[]
        for w,g,ps in lev:
            for s,S in(('b',b),('c',c)):
                h=mul(mul(g,S),a);w2=w+s
                if any(f in w2 for f,_ in forb): continue
                p=P(h)
                if p==ps[0]:forb.append((w2,name(h)));continue
                if p in ps: raise SystemExit('inconsistent')
                new.append((w2,h,ps+(p,)))
        lev=new;k+=1
        tot.append(sum(1 for q in lev if 'b' in q[0]))
        if len(lev)>200000:break
    print('allowed words with a b, by length',tot)
    print('minimal words w with a s1 a..sk a = element of D:',forb[:maxprint*3],len(forb))
for f in sys.argv[1:]:
    L=open(f).read().split('\n')
    for i,x in enumerate(L):
        if 'NO LOOP' in x and x.startswith('N='):
            print(x);run([eval(y) for y in L[i+1:i+4]])
