import functools,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
red=lambda w:functools.reduce(lambda s,c:s[:-1] if s and s[-1]==c else s+c,w,'')
com=lambda x,y:red(x+y+x[::-1]+y[::-1])
sw=lambda s:s.translate(str.maketrans('ab','ba'))
rl=lambda p:[red(f'c{p}c{p}'),red(f'aba{p}aba{p}')]
def rels(P):
    R=sum((rl(p) for p in P),[]);return [x for x in R+[com(P[i],P[j]) for i in range(len(P)) for j in range(i)] if x]
def ex(l,m,L,lim,mode='EXCL'):      # L: list of (name, relators) -> {name: verdict}, two processes
    def run(X):return subprocess.run(['./so',str(l),str(m),mode,str(lim)],input=''.join(f"{n}|{';'.join(x)}\n" for n,x in X),capture_output=True,text=True).stdout
    with ThreadPoolExecutor(2) as e:o=list(e.map(run,[L[0::2],L[1::2]]))
    return {y.split('\t')[0]:y.split('\t')[2] for x in o for y in x.split('\n') if y and y[0]!='#'}
