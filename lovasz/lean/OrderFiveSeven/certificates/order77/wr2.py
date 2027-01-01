# trees for the 19 relations with cases
from wr import *
def merge(i,n):
    if n[0]=='FAIL':
        S=n[1]; f=f'tfo/{i}_{"_".join(map(str,S))}.pkl'
        return pickle.load(open(f,'rb'))
    if n[0]=='excl': return n
    return ('conn',n[1],n[2],n[3],[(j,merge(i,m)) for j,m in n[4]])
if __name__=='__main__':
    t=time.time(); i=int(sys.argv[1]); n=[n for k in(0,1) for a,n,q in pickle.load(open(f'td{k}.pkl','rb')) if a==i][0]
    m=Em(i,str(i)); m.go(merge(i,n)); s=wrap_(m.out); open(f'out2/R{i}.lean','w').write(s); print(i,len(s),len(m.out),time.time()-t)
