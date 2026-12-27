# retry.py PROGRAM list output limit [first]: lines still open in out/list.output are given to PROGRAM again with a table of `limit` rows;
# with `first` only the lines that the first program (out/list.tsv) decided.
import sys,subprocess
prog,f,o,lim=sys.argv[1:5];rd=lambda p:[x.rstrip('\n').split('\t') for x in open(p) if x[0]!='#']
B=rd(f'out/{f}.{o}');A=rd(f'out/{f}.tsv') if len(sys.argv)>5 else B;I=[x.rstrip('\n') for x in open(f'in/{f}.in')]
todo=[i for i,(a,b) in enumerate(zip(A,B)) if b[-1]=='open' and (a is b or a[2]!='open')];assert len(A)==len(B)==len(I)
if todo:
    r=[x for x in subprocess.run([prog,'7','7','ONE',lim],input=''.join(I[i]+'\n' for i in todo),capture_output=True,text=True).stdout.split('\n') if x and x[0]!='#'];assert len(r)==len(todo)
    for i,x in zip(todo,r):B[i]=x.split('\t')
    open(f'out/{f}.{o}','w').write(''.join('\t'.join(b)+'\n' for b in B))
