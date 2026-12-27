# independent check of one strict example: PGL-type perms of 8 points (0..7) x Dih_n; no use of the C++ code
import re,sys
L=open('strict.txt').readline();n=int(re.search(r' n=(\d+)',L)[1]);side=int(re.search(r' s=(\d+)',L)[1])
pr=[tuple(map(int,p.split())) for p in L.split(':')[1].split('/')[:3]]
def mk(p,rot): return (p,rot)   # generator: (perm, reflection x -> rot - x)
gens=[(pr[0],0,1),(pr[1],0,1),(pr[2],1,1)]
def mul(x,y): # (p,t,e): t rotation, e flip
    p=tuple(x[0][i] for i in y[0]); t=(x[1]-y[1] if x[2] else x[1]+y[1])%n; return (p,t,x[2]^y[2])
a,b,c=gens
if side==1:a,b=b,a
e=(tuple(range(8)),0,0);el={e:0};q=[e]
for x in q:
    for g in (a,b,c):
        y=mul(x,g)
        if y not in el: el[y]=len(q);q.append(y)
N=len(q);R=[[el[mul(x,g)] for x in q] for g in (a,b,c)]
def orb(f,start):
    pass
def cycles(nx1,nx2):
    lab=[-1]*N;k=0
    for i in range(N):
        if lab[i]<0:
            x=i
            while lab[x]<0:
                lab[x]=k;x=nx1(x);lab[x]=k;x=nx2(x)
            k+=1
    return lab,k
A,B,C=R
pt,v=cycles(lambda x:B[x],lambda x:C[x])
E=set();x=0
while x not in E: E.add(x);x=A[x];E.add(x);x=C[x]
S={pt[x] for x in E}
cy,t=cycles(lambda x:B[x],lambda x:A[x] if x in E else C[x])
g=t-(v-len(S))
deg=len({pt[A[x]] for x in range(N) if pt[x]==0})
assert mul(mul(mul(a,b),mul(a,b)),mul(a,b))==e
print('|G|',N,'|ac|',len(E)//2,'v',v,'d',deg,'|S|',len(S),'|U|',v-len(S),'cycles left on S: g =',g,'-> strict forest needs g <= |U|-1:',g<=v-len(S)-1)
