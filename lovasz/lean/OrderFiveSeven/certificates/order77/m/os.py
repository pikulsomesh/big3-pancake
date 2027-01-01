# one-sided items: loops from the relation alone; item 46
from sp import *
D={}
def el(P,w,lims=(300,1000,3000,10000,30000,100000,300000,1000000,3000000)): return next((g for L in lims for g in [ct.tr(P,w,'e',L)] if g),None)
for n,k in (('B3',0),('B4',1),('C2',33),('C4',4),('D4',11)):
    r=A[k][1]; g=el([ct.sw(r)],wl(n)); D[n]='['+ct.ed(g)+']'; print(n,r,len(g),flush=True)
pickle.dump(D,open('m/os.pkl','wb'))
