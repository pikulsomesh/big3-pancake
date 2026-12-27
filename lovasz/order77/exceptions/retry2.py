# retry2.py PROGRAM list rows: lines still open in exceptions/out/list.check2 are given to the second program again; then the two programs are compared
import sys,subprocess,re
prog,f,lim=sys.argv[1:4];d='exceptions/';I=[x.rstrip('\n') for x in open(f'{d}in/{f}.in')];rd=lambda p:[x.rstrip('\n').split('\t') for x in open(p) if x[0]!='#']
A=rd(f'{d}out/{f}.tsv');B=rd(f'{d}out/{f}.check2');assert len(A)==len(B)==len(I)
for i,b in enumerate(B):
    if b[-1]=='open' and A[i][-1]!='open':B[i]=subprocess.run([prog,'7','7','ONE',lim],input=I[i]+'\n',capture_output=True,text=True).stdout.split('\n')[0].split('\t')
open(f'{d}out/{f}.check2','w').write(''.join('\t'.join(b)+'\n' for b in B))
def s(v):
    q=re.match(r'finite, (order )?(\d+)',v);return 'excluded' if 'excl' in v else f"finite {int(q[2])//(14 if q[1] else 1)}" if q else v
a=[s(x[-1]) for x in A];b=[s(x[-1]) for x in B]
print(f,len(a),'lines:',{k:sum(x.split()[0]==k for x in a) for k in('excluded','finite','open')},'contradictions',sum(x!=y and 'open' not in(x,y) for x,y in zip(a,b)),'not confirmed',sum(y=='open'!=x for x,y in zip(a,b)))
