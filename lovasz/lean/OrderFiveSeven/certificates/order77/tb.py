# root nodes: links that use the relation alone
import plan4,sys
from plan4 import *
from ta import RL
t=time.time(); Hall=list(range(16,52))
def full(H,E):
    G=base(set(H))
    for a,ds,b,z in E: G.add(a,b,z[0])
    return G.done()
def grow(E,first=()):
    H=[]
    if not full([],E): return None
    for j in list(first)+[j for j in Hall if j not in first]:
        if full(H+[j],E): H.append(j)
    return H
def free(E,K,cap):
    o=[]
    for e in E:
        if len(mids(e))<=cap and all(clean(w,K) for w in mids(e)): o.append(e)
    return o
def root(i):
    r=RL[i]; r_=[]
    E0=edges([('k',[r],'')],100000,1)['k']; a=grow(E0)
    E=edges([('k',[r],'')],100000,2)['k']; E1=free(E,[r],1); b=grow(E1)
    return i,r,len(E0),a and 36-len(a),len(E1),b and 36-len(b),E1,b
if __name__=='__main__':
    X=range(0,72)
    with ThreadPoolExecutor(6) as ex_: R=list(ex_.map(root,X))
    for x in R: print(x[:6])
    print(time.time()-t); pickle.dump(R,open('tb.pkl','wb'))
