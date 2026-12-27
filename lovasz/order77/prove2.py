# prove2.py CHK list: lines of out/list.check2 that are NOT PROVED are given to the second program again with a table of 30000000 rows.
import sys,subprocess
chk,f=sys.argv[1:];B=[x.rstrip('\n').split('\t') for x in open(f'out/{f}.check2')];J=[]
for x in open(f'in/{f}.in'):
    n,r,w=x.rstrip('\n').split('|');J+=[(n,r,u) for u in w.split(';')]
assert [b[0] for b in B]==[j[0] for j in J]
for i,b in enumerate(B):
    if b[2]!='proved':B[i]=subprocess.run([chk,'7','7','PROVE','30000000'],input='|'.join(J[i])+'\n',capture_output=True,text=True).stdout.rstrip('\n').split('\t')
open(f'out/{f}.check2','w').write(''.join('\t'.join(b)+'\n' for b in B))
