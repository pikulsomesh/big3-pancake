# every subset of every maximal set, without assuming that fewer relations are always better
import subprocess
D='/root/chk/o59/data/'
P=lambda f:[frozenset(x.strip().split(' & ')) for x in open(f)]
five=frozenset(['abcbcbabcbcbcbabcbcbcbcbabcbcbcb','abcabcbcbcbabcabcbcbcb','abcbcabcbcbcbabcbcabcbcbcb','abcbabcbcbcbabcbcbcbcbcbabcbcbcb','abcbcbcbabcbcbcbcabcbcbcbabcbcbcbc'])
todo=set(P(D+'S_5_9.txt'));seen=set(todo);n=0
while todo:
    L=list(todo);todo=set();n+=len(L)
    open('t.txt','w').write('\n'.join(' & '.join(sorted(s)) for s in L)+'\n')
    subprocess.run('python3 cls.py 59 t.txt > ct.txt 2>/dev/null; split -n r/2 -d ct.txt tt_; (./cnt < tt_00 > r_00)& ./cnt < tt_01 > r_01; wait',shell=True)
    # map by name
    R={}
    for f in('r_00','r_01'):
        for x in open(f):
            y=x.split();R[frozenset(y[-1].split('&'))]=None if y[0]=='NEAR' else (int(y[0]),int(y[1]))
    c=dict(near=0,five=0,ok=0,exact_only=0,bad=0)
    for s in L:
        r=R[s]
        if r is None:k='near'
        elif r[1]>0:k='ok'
        elif r[0]>0:k='exact_only'
        elif five<=s:k='five'
        else:k='bad';print('BAD',r,sorted(s))
        c[k]+=1
        if k!='ok':
            for x in s:
                t=s-{x}
                if t and t not in seen:seen.add(t);todo.add(t)
    print(len(L),c,flush=True)
print('sets',n)
