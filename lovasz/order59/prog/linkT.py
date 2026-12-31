# linkT.py l m P Q T1,T2,.. : one state (P side 1, Q side 2) together with each T relation of side 1; prints verdicts, writes links to linksT_l_m.in
from link import *
import time
l,m=map(int,sys.argv[1:3]);P,Q=sys.argv[3:5];TT=sys.argv[5].split(',');sec=sys.argv[6]
A=Side(l,m,(P,));B=Side(m,l,(Q,))
def job(j):
    s,t=j;sd,own,oth,a_,b_,d=((A,P,Q,l,m,1),(B,Q,P,m,l,0))[s]
    X=exits(sd,(own,));xs=[z+sd.D[i] for z,i in X];tt=t if s==0 else sw(t);R=rels([own,sw(oth)])+[tt]
    o=subprocess.run(['./so',str(a_),str(b_),'LINK','8000000','400000',sec,'6'],input=';'.join(R)+'|'+';'.join([own,sw(oth)])+'|'+';'.join(xs)+'\n',capture_output=True,text=True).stdout.split('\n');L=[]
    for x in o:
        if '|' in x:
            fr,to,h,w,u=x.split('|');i,k,q=map(int,h.split(','));dd={}
            if i:dd['t']=i
            if k:dd[(own,'~'+oth)[q]]=k
            f=lambda y:(y[0],sd.D.index(y[1:]));L.append(((own,),(oth,),f(fr),f(to),dd,w,u))
    r=verdict(sd,(own,),(oth,),[x[:5] for x in L],d)
    if r=='ok':
        K=list(L)
        for x in list(K):
            Y=[y for y in K if y is not x]
            if verdict(sd,(own,),(oth,),[y[:5] for y in Y],d)=='ok':K=Y
        with open(f'linksT_{l}_{m}.in','a') as F:
            for own_,oth_,a,b,h,w,u in K:F.write(f"{s+1}|{own}|{oth}|{t}|{a[0]}{a[1]}|{b[0]}{b[1]}|{h}|{w}|{u}\n")
    return j,r,len(L)
with ThreadPoolExecutor(2) as e:
    for x in e.map(job,[(s,t) for t in TT for s in(0,1)]):print(*x,flush=True)
