import sys; sys.path[:0]=['/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/certificates','/tmp/lp','/tmp/lp/m']
import certs,plan4; from plan4 import *
import ct; ct.extraP[:]=exP
import re,time
certs.GEN[0]='/tmp/bin77/gen'
OFS='/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/'
A=json.load(open('/tmp/lp/hexleft.json'))
R1i=R1
def prv(R,ws,lim):
    o=subprocess.run(['/tmp/o7/reld','7','7','PROVED',str(lim)],input=f"x|{';'.join(R)}|{';'.join(ws)}\n",capture_output=True,text=True,cwd='/tmp/o7').stdout.split('\n')
    E=[l for l in o if 'EXCLUDED' in l]; E and print('EXCLUDED',lim,flush=True); return [l.split('\t')[2].startswith('proved') for l in o if l.count('\t')>=2 and 'EXCLUDED' not in l]
def reason(R,L,both=True):
    ws=[(s,n) for s in ((0,1) if both else (0,)) for n in sorted(set(ct.extra)|{x for p in ct.extraP for x in p})]
    o=prv(R,[ct.sw(ct.cyc(n)) if s else ct.cyc(n) for s,n in ws],L); P={w for w,y in zip(ws,o) if y}
    if not P: return None
    c=[[(s,n)] for s,n in ws if (s,n) in P and n in ct.extra]+[[(s,i),(s,j)] for s in (0,1) for i,j in ct.extraP if {(s,i),(s,j)}<=P]
    b=None
    for x in c[:6]:
        g=[next((y for l in (1000,3000,10000,30000,100000,300000,1000000) if l<=4*L for y in [ct.tr(R,ct.sw(ct.cyc(n)) if s else ct.cyc(n),'e',l)] if y),None) for s,n in x]
        if None in g: continue
        s=x[0][0]; t=('.one' if len(x)==1 else '.two')+f' {str(bool(s)).lower()} '+' '.join(str(n) for _,n in x)+' '+' '.join(ct.ed(y) for y in g)
        if b is None or len(t)<len(b): b=t
    return b
ct.reason=reason
TW=[14,41,45,47,50,0,1,2,4,5,6,10,11,15,20,21,31,32,33,37,38,40,49,3,7,9,12,13,19,24,25,28,36,43,44,18,22,23,34,35,39,52]
OPEN={(A[k][0],R1.index(A[k][1])) for k in TW}
def one(p):
    j,i=p; t=time.time()
    x=ct.ct(rels([WD[j]])+[R1[i]],[WD[j]],(3000,30000,300000,2000000)); return p,x,time.time()-t
if __name__=='__main__':
    P=[(j,i) for j in (3,4,6,9,10,11,12,13,14,15) for i in range(72) if (j,i) not in OPEN]
    D={}; fo='m/hx.pkl'
    with ThreadPoolExecutor(4) as e:
        for p,x,t in e.map(one,P):
            D[p]=x
            if x is None or t>20 or len(x)>100000: print(p,x and x[:4],x and len(x),round(t,1),flush=True)
            if len(D)%40==0: print(len(D),sum(len(y) for y in D.values() if y),flush=True)
    pickle.dump(D,open(fo,'wb')); print('END',len(D),sum(len(y) for y in D.values() if y))
