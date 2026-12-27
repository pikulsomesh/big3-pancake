from grps import *
import subprocess,sys
run=lambda f,w,extra=[]:print(subprocess.run(['./loop',w,'1','100']+extra,stdin=open(f),capture_output=True,text=True).stdout,flush=True)
w='abacac'*2;ws=w.translate(str.maketrans('ab','ba'))
for p in(13,29,41,43):
    for th in roots(p):
        T=refl_group((1,2),p,th);write(T,'g.txt');print('E0 p',p,'theta',th,'side 1');run('g.txt',w) if T[0] else 0
for p in(13,29,41):
    R=roots(p)
    for y in R:
        z=(y*y-2)%p
        for (u,v,W) in((y,z,None),):
            G=sl_group(p,u,v);Q=sl_group(p,u,v,True)
            # which of the two exchanged loops is closed in Q
            for word,sw in((w,False),(ws,True)):
                x=0
                for c in w:x=(swap(Q) if sw else Q)[x]['abc'.index(c)]
                if x==0:
                    write(swap(Q) if sw else Q,'q.txt');write(swap(G) if sw else G,'G.txt');print('SL(2,%d).2'%p,'y,z',u,v,'exchanged' if sw else '');run('q.txt',w,['G.txt'])
