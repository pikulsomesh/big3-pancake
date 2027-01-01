from sp import *
D=pickle.load(open('m/sp.pkl','rb')); W={}
for (k,l),(n,d,c) in D.items():
    if n=='D4' or None in c: continue
    (i,r,_),(j,q,_)=A[k],A[l]; P=rels([WD[i]])+[r]+[ct.sw(y) for y in rels([WD[j]])+[q]]; W[k,l]=ct.wd(P,wl(n)); print(k,l,n,len(d),W[k,l] and len(W[k,l]),flush=True)
pickle.dump(W,open('m/spw.pkl','wb'))
