# all failing states of fail2.py, with every T relation that is open together with the minimal state and the links of linksT
import sys,runpy,io,contextlib
l,m=sys.argv[1:3]
with contextlib.redirect_stdout(io.StringIO()):g=runpy.run_path('fail2.py',init_globals={})
F,vd,A,B,LK=[g[k] for k in('F','vd','A','B','LK')];from collections import defaultdict
LT=defaultdict(list);f=lambda q:(q[0],int(q[1:]))
for x in open(f'linksT_{l}_{m}.in'):
    y=x.rstrip('\n').split('|');LT[int(y[0]),(y[1],y[2]) if y[0]=='1' else (y[2],y[1]),y[3]].append(((y[1],),(y[2],),f(y[4]),f(y[5]),eval(y[6])))
bad=0
for S,T,a,b in F:
    D=[k for k in LT if k[1][0] in S and k[1][1] in T];ts={k[2] for k in D};st={k[1] for k in D}
    r={(t,p):(vd(A,S,T,LK[1]+LT[1,p,t]),vd(B,T,S,LK[2]+LT[2,p,t])) for t in ts for p in st if (1,p,t) in LT or (2,p,t) in LT}
    print(S,T,'cases',len(r),'not ok',[x for x in r.items() if 'ok' not in x[1]]);bad+=not r or any('ok' not in x for x in r.values())
print('failing states',len(F),'left',bad)
