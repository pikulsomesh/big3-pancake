# retry.py CHK l m list: lines that the first program decided and the second left open are given to the second again with a table of 8000000 rows.
import sys,subprocess
chk,l,m,f=sys.argv[1:];K=l+m;rd=lambda p:[x.rstrip('\n').split('\t') for x in open(p) if x[0]!='#']
A=rd(f'out/{K}/{f}.tsv');B=rd(f'out/{K}/{f}.check2');I=[x.rstrip('\n') for x in open(f'in/{K}/{f}.in')]
todo=[i for i,(a,b) in enumerate(zip(A,B)) if a[2]!='open' and b[-1]=='open']
if todo:
    r=subprocess.run([chk,l,m,'ONE','8000000'],input=''.join(I[i]+'\n' for i in todo),capture_output=True,text=True).stdout.split('\n')
    for i,x in zip(todo,r):B[i]=x.split('\t')
    open(f'out/{K}/{f}.check2','w').write(''.join('\t'.join(b)+'\n' for b in B))
