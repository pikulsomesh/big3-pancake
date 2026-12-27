from grps import *
import subprocess
run=lambda f,w,extra=[]:print(subprocess.run(['./loop',w,'3','100']+extra,stdin=open(f),capture_output=True,text=True).stdout,flush=True)
w='abacac'*2;ws=w.translate(str.maketrans('ab','ba'))
print('=== SL(2,p) covers, |N| = 2')
for p in(13,29):
    R=roots(p)
    for y in R:
        z=(y*y-2)%p
        G=sl_group(p,y,z);Q=sl_group(p,y,z,True)
        for word,sw in((w,False),(ws,True)):
            x=0;g=0
            for c in word:x=Q[x]['abc'.index(c)];g=G[g]['abc'.index(c)]
            if x==0:
                print('p',p,'y,z',y,z,'sides exchanged' if sw else '','w trivial in G:',g==0)
                write(swap(Q) if sw else Q,'q.txt');write(swap(G) if sw else G,'G.txt');run('q.txt',w,['G.txt'])
print('=== fibre products with the dihedral group of order 14, |N| = 7')
def fibre(Q):
    d=lambda f,h:((f[0]^h[0]),(f[1]+(-1)**f[0]*h[1])%7);r=[(1,0),(1,0),(1,1)];g=[0,1,2]
    return table(g,lambda x,i:(Q[x[0]][i],d(x[1],r[i])),(0,(0,0)))
for p,nm in((7,(1,2)),(13,(1,2)),(29,(1,2))):
    for th in roots(p)[:2]:
        Q=refl_group(nm,p,th);G=fibre(Q);print('p',p,'theta',th,len(Q),len(G));write(Q,'q.txt');write(G,'G.txt');run('q.txt',w,['G.txt'])
