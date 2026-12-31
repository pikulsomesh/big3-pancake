from states import *
def exits(sd,S):
    A=sd.analyse(S);return A if isinstance(A,str) else A[0]
def find(l,m,sd,own,other,rows,lt,sec,md):
    X=exits(sd,own)
    if isinstance(X,str):return [],X
    P=list(own)+[sw(q) for q in other];xs=[z+sd.D[i] for z,i in X]
    o=subprocess.run(['./so',str(l),str(m),'LINK',str(rows),str(lt),str(sec),str(md)],input=';'.join(rels(P))+'|'+';'.join(P)+'|'+';'.join(xs)+'\n',capture_output=True,text=True).stdout.split('\n')
    L=[]
    for x in o:
        if '|' in x:
            fr,to,h,w,u=x.split('|');i,j,q=map(int,h.split(','));d={}
            if i:d['t']=i
            if j:
                n=P[q] if q<len(own) else '~'+other[q-len(own)]
                d[n]=j
            f=lambda y:(y[0],sd.D.index(y[1:]));L.append((tuple(own),tuple(other),f(fr),f(to),d,w,u))
    return L,o[-2] if len(o)>1 else ''
if __name__=='__main__':
    l,m=map(int,sys.argv[1:3]);W1,W2,v=load(l,m);A,B=Side(l,m,W1),Side(m,l,W2)
    for nm,sd,W,a,b,d in(('1',A,W1,l,m,1),('2',B,W2,m,l,0)):
        def job(w):
            r0=verdict(sd,(w,),(),[],d)
            if r0 not in('parity','no arc'):return w,r0,r0,[],''
            L,info=find(a,b,sd,(w,),(),1000000,40000,8,4);return w,r0,verdict(sd,(w,),(),[x[:5] for x in L],d),L,info
        with ThreadPoolExecutor(2) as ex_:
            for w,r0,r1,L,info in ex_.map(job,W):print(nm,w,r0,'->',r1,len(L),info,flush=True)
