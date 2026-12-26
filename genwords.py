import sys
def apply(p,k): return p[:k][::-1]+p[k:]
n=int(sys.argv[1]); Lmax=int(sys.argv[2])
fl=[n,n-1,n-2]; p0=tuple(range(n)); out=set()
def canon(w):
    # dedupe cyclic rotations/reversals
    L=len(w); c=[]
    for s in (w, w[::-1]):
        for i in range(L): c.append(s[i:]+s[:i])
    return min(c)
def rec(p,w):
    if len(w)>=4 and len(w)%2==0 and p==p0 and w[0]!=w[-1]: out.add(canon(tuple(w)))
    if len(w)==Lmax: return
    for g in range(3):
        if w and w[-1]==g: continue
        rec(apply(p,fl[g]),w+[g])
rec(p0,[])
# expand back to all rotations+reversals (needed since we start walks at every vertex)
allw=set()
for w in out:
    L=len(w)
    for s in (w,w[::-1]):
        for i in range(L): allw.add(s[i:]+s[:i])
print(len(allw))
for w in sorted(allw,key=len): print(len(w),' '.join(map(str,w)))
