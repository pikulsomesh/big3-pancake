import itertools,sys
def apply(p,k): return p[:k][::-1]+p[k:]
for n in range(5,12):
    p0=tuple(range(n)); found=[]
    for k in range(2,15):
        for a in itertools.product((1,2),repeat=k):
            p=p0
            for x in a:
                p=apply(p,n); p=apply(p,n-x)
            if p==p0: found.append(a)
        if found: break
    print(n,'shortest alternating length',2*k if found else None, found[:4], len(found))
