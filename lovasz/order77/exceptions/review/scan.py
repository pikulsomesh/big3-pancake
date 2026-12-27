from grps import *
from psl import ev
import subprocess,collections
seen=collections.Counter()
def t_order(T):
    x=0;k=0
    while 1:
        for c in 'abac':x=T[x]['abc'.index(c)]
        k+=1
        if x==0:return k
def fibre(Q):
    d=lambda f,h:((f[0]^h[0]),(f[1]+(-1)**f[0]*h[1])%7);r=[(1,0),(1,0),(1,1)]
    return table([0,1,2],lambda x,i:(Q[x[0]][i],d(x[1],r[i])),(0,(0,0)))
def test(T,n):
    k=t_order(T)
    if k<3:return
    write(T,'s.txt');o=subprocess.run(['./loop2','abac'*k,'1','0'],stdin=open('s.txt'),capture_output=True,text=True).stdout.split('\n')
    if 'parity' in ''.join(o) or 1:print(n,'k',k,'|',o[0][o[0].index('v '):],'|',*o[1:2],flush=True)
for p in(7,13,29):
    for nm in reps():
        for th in roots(p):
            T=refl_group(nm[0],p,th)
            if len(T)<200:continue
            for q,s in((T,''),(swap(T),'~')):test(q,f'refl{nm[0]} p{p} th{th}{s}')
            if p<29:F=fibre(T);test(F,f'refl{nm[0]} p{p} th{th} x7')
    if p>7:
        for y in roots(p):
            for z in roots(p):
                try:T=sl_group(p,y,z)
                except Exception:continue
                if len(T)>100:test(T,f'SL {p} {y} {z}')
