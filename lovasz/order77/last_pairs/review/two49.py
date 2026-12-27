import sys;sys.argv=['x','77']
from l77 import *
pw=lambda w,i:w*i if i>=0 else inv(w)*-i
ln=open(DIR+'in/links.in').read().split('\n')[48];nam,p,fr,to,v,W,d1,d2=ln.split('|');p=p.split(';');v=list(map(int,v.split(',')));print(ln,file=sys.stderr)
a,b=nam.split(' & 2:');assert p==[a,sw(b)]
z=pw('abac',v[0])+pw(p[0],v[1])+pw(p[1],v[2]) if len(p)>1 else 0;t=W+d1+'a'+inv(d2)+('a' if to[0]=='y' else '')+inv(z)
open('l49.txt','w').write(f"line49|{';'.join(rels(p))}|{t}\n")
open('cross.txt','w').write(f"cross|{';'.join(rels(['bcbcbacacabcbcbc',sw('bcbcbacacacabcbcbc')]))}\n")
# control: a false statement must not be proved, a wrong pair must not have 2184 points
open('ctl.txt','w').write(f"control|{';'.join(rels(p))}|{t+'bc'}\n")
