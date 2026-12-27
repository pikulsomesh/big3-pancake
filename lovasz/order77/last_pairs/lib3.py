# lib3.py: helpers; run in the folder order77 with BIN = folder of the compiled programs R (relations.cpp)
import functools,subprocess,re,os
red=lambda w:functools.reduce(lambda s,c:s[:-1] if s and s[-1]==c else s+c,w,'')
com=lambda x,y:red(x+y+x[::-1]+y[::-1])
sw=lambda s:s.translate(str.maketrans('ab','ba'))
rl=lambda p:[red(f'c{p}c{p}'),red(f'aba{p}aba{p}')]
def rels(P):
    R=sum((rl(p) for p in P),[]);return R+[com(P[i],P[j]) for i in range(len(P)) for j in range(i)]
t='abac'
pw=lambda w,i:w*i if i>=0 else w[::-1]*-i
EX=[tuple(x.split()) for x in open('in/exceptions.txt')]
X={'E0':(['abcbabca'],rels(['abcbabca'])+['bacacabacaca']),'E1':([],['abcbabcbabacabac','bacabacababcbabc']),'E2':([],['abcbabcbcbabcbcbcbabcbcb'])}
for i,(p,q) in enumerate(EX):X[f'P{i+1}']=([p,sw(q)],rels([p,sw(q)]))
def one(L,lim,prog='R',l=7,m=7,to=600):        # list of (name, relators) -> verdicts
    r=subprocess.run(['timeout',str(to),os.environ.get('BIN','.')+'/'+prog,str(l),str(m),'ONE',str(lim)],input=''.join(f"{n}|{';'.join(x)}\n" for n,x in L),capture_output=True,text=True).stdout.split('\n')
    return {y.split('\t')[0]:y.split('\t')[-1] for y in r if y and y[0]!='#'}
def sh(v):return 'x' if v.startswith('excl') else '?' if v=='open' else v.replace('finite, order ','F').replace('finite, ','f').replace(' points','')
