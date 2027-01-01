import sys,glob,json
from collections import Counter,defaultdict
N='/mnt/project-files/lovasz-five/order77-lean/'; P='/home/claude/big3-pancake/lovasz/order77/out/'
def rd(fs):
    for f in fs:
        for L in open(f):
            if L[0]==' ' or L[0]=='#' or '\t' not in L: continue
            a=L.rstrip('\n').split('\t'); yield a[0],a[-1]
op=lambda v:v.startswith('open')
WT={}   # (word, side, rel) -> open
for n,v in rd(glob.glob(N+'p?.out')):
    x,y=n.split(' & '); WT[x[2:],y[0],y[2:]]=v
WW={};CR={}
for n,v in rd([P+'WW.tsv']):
    x,y=n.split(' & '); WW[x,y]=WW[y,x]=v
for n,v in rd([P+'cross.tsv']):
    x,y=n.split(' & 2:'); CR[x,y]=CR[y,x]=v
# my larger tables
for n,v in rd(glob.glob('/tmp/o7/q?.out')):
    x,y=n.split(' & ')
    if x[0]=='w' and y[0]=='w':
        k=(x[2:],y[2:])
        if not op(v): CR[k]=CR[k[::-1]]=v
TT={}
for n,v in rd(glob.glob(N+'x?.out')):
    if ' & 2:' not in n: continue
    x,y=n.split(' & 2:'); TT[x,y]=v
words=sorted({k[0] for k in WT}); T1=sorted({k[2] for k in WT if k[1]=='1'}); T2=sorted({k[2] for k in WT if k[1]=='2'})
E1={'abcbabcb','bcbcbcbcbcabca'}
W=[w for w in words if w not in E1]
print(len(W),len(T1),len(T2),len(TT))
if __name__=='__main__':
    tot=0;prs=Counter();rs=Counter()
    for r in T1:
        for s in T2:
            v=TT.get((r,s)) or TT.get((s,r),'?')
            if v=='?': 
                rs['?']+=1
            elif not op(v): continue
            A=[w for w in W if op(WT[w,'1',r]) and op(WT[w,'2',s])]
            B=[w for w in W if op(WT[w,'2',r]) and (s not in T1 or op(WT[w,'1',s]))]
            for p in A:
                for q in B:
                    if op(CR.get((p,q),'open?')): tot+=1; prs[tuple(sorted((p,q)))]+=1; rs[(r,s)]+=1
    print(tot,len(prs),len(rs)); 
    for k,c in prs.most_common(): print(c,k)
    for k,c in rs.most_common(400): print(c,k)
