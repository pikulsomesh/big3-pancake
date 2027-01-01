import subprocess,sys
L=dict(l.strip().split('|') for l in open('/tmp/x2'))
n,xs=sys.argv[1:3]
D=subprocess.run(['/tmp/bin57/table','7','7','b,c']+L[n].split(';'),capture_output=True,text=True).stdout.split('\n')
open('/tmp/tb.txt','w').write(D[0]+'\n'+D[7])
r=subprocess.run(['m/fl','/tmp/tb.txt',xs.translate(str.maketrans('bc','12')),'1'],capture_output=True,text=True); print(n,r.stderr,len(r.stdout.split()),max(map(len,r.stdout.split()),default=0))
