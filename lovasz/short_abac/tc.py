import sys
from collections import deque
sys.setrecursionlimit(10000)
def tc(rels,sub,maxc):
    # involutory generators a b c ; HLT with coincidences
    G='abc'; T=[dict()]; par=[0]
    def find(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    def merge(x,y):
        q=[(x,y)]
        while q:
            x,y=q.pop(); x=find(x);y=find(y)
            if x==y: continue
            if x>y: x,y=y,x
            par[y]=x
            for g,z in list(T[y].items()):
                T[y].pop(g); z0=z
                if T[z0].get(g)==y: T[z0].pop(g)
                z=find(z); xx=find(x)
                if g in T[xx]: q.append((T[xx][g],z))
                elif g in T[z]: q.append((T[z][g],xx))
                else: T[xx][g]=z; T[z][g]=xx
    def new(x,g):
        T.append({}); par.append(len(T)-1); y=len(T)-1; T[x][g]=y; T[y][g]=x; return y
    def scan(x,w,fill):
        x=find(x)
        while True:
            f=x;i=0;b=x;j=len(w)-1
            while i<=j and w[i] in T[f]: f=find(T[f][w[i]]); i+=1
            if i>j:
                if f!=b: merge(f,b)
                return
            while j>=i and w[j] in T[b]: b=find(T[b][w[j]]); j-=1
            if j<i: merge(f,b); return
            if j==i: T[f][w[i]]=b; T[b][w[i]]=f; return
            if not fill: return
            new(f,w[i])
    for w in sub: scan(0,w,True)
    x=0; live=1
    while x<len(T):
        if find(x)==x:
            for w in rels:
                if find(x)!=x: break
                scan(x,w,True)
            if find(x)==x:
                for g in G:
                    if g not in T[x]: new(x,g)
        x+=1
        if len(T)>maxc: return None,sum(1 for i in range(len(T)) if par[i]==i)
    return sum(1 for i in range(len(T)) if par[i]==i),None
def grp(l,m,k,extra=()): # |ac| | l, |bc| | m, |abac| | k
    return ['ab'*3,'ac'*l,'bc'*m,'abac'*k]+list(extra)
if __name__=='__main__':
    for l,m,k in [(3,3,2),(3,3,3),(3,5,3),(5,5,3),(5,5,2),(3,5,2),(5,5,4),(3,5,4),(5,7,4),(7,7,4),(3,7,4)]:
        r=tc(grp(l,m,k),['b','c'],3000000 if (l,m,k)==(5,5,3) else 400000); print((l,m,k),'index of <b,c>:',r, 'order' , None if r[0] is None else r[0]*2*m,flush=True)
