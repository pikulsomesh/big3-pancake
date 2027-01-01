# special pairs: loops with derived relations and exceptions
from lx import *
LP={'B3':('bc',3),'B4':('bc',4),'C2':('bcbcc',2),'B7':('bc',7),'D4':('bccc',4),'C4':('bcc',4)}
wl=lambda n:''.join('a'+y for y in LP[n][0]*LP[n][1])
SP=[((3,13),'B3'),((19,43),'C2'),((36,36),'B4'),((9,9),'B7'),((9,13),'B7'),((49,49),'B7')]+[(p,'D4') for p in ((2,11),(6,11),(7,11),(9,11),(10,11),(11,11),(13,11),(25,40))]
def f(z):
    (k,l),n=z; (i,r,_),(j,q,_)=A[k],A[l]; P=rels([WD[i]])+[r]+[ct.sw(y) for y in rels([WD[j]])+[q]]; w=wl(n); Q=[WD[i],ct.sw(WD[j])]
    d=next((g for L in (1000,3000,10000,30000,100000,300000,1000000,3000000) for g in [ct.tr(P,w,'e',L)] if g),None)
    X=LX.get(n,[]) if n in('B7','D4') else []
    return (k,l),n,d and '['+ct.ed(d)+']',[ct.ct(P+[w,x],Q,(3000,30000,300000,2000000),rs=False) for x in X]
if __name__=='__main__':
    D={}
    with ThreadPoolExecutor(3) as e:
        for p,n,d,c in e.map(f,SP): D[p]=(n,d,c); print(p,n,d and len(d),[x and len(x) for x in c],flush=True)
    pickle.dump(D,open('m/sp.pkl','wb')); print('END')
