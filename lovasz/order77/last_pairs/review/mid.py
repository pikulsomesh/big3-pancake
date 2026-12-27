from gen3 import *
p,fr,to,v,W,d1,d2=[x for x in LK if x[1]=='y4'][0];z=pw('abac',v[0])+pw(p[0],v[1])+pw(p[1],v[2])
nf=lambda w:tuple(dm(x) for x in red(w).split('a'))
t=nf(W+d1+'a'+inv(d2)+'a'+inv(z));print([d for d in D if nf(w1+d+inv(w2)+inv(z))==t],d1,d2)
