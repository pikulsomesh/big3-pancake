from rule import *
import sys
def ins_next(C,y,anchor,side):
    C=list(C); i=C.index(anchor); L=len(C)
    l,r=C[(i-1)%L],C[(i+1)%L]
    # side: 'small' -> insert between anchor and its smaller neighbour
    tgt = min(l,r) if side=='small' else max(l,r)
    if L==2: tgt=C[(i+1)%L]
    if tgt==r: return canon_br(C[:i+1]+[y]+C[i+1:])
    else: return canon_br(C[:i]+[y]+C[i:]) if i>0 else canon_br([y]+C)
rules={
 'min-small': lambda x,C,n: ins_next(C,n,min(C),'small'),
 'min-large': lambda x,C,n: ins_next(C,n,min(C),'large'),
 'max-small': lambda x,C,n: ins_next(C,n,max(C),'small'),
 'max-large': lambda x,C,n: ins_next(C,n,max(C),'large'),
}
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 8
for name,g in rules.items():
    S={(4,(1,2,3))}; res=[]
    for n in range(5,NMAX+1):
        Snew={(n,C) for C in bracelets(list(range(1,n)))}
        for (x,C) in S: Snew.add((x,g(x,C,n)))
        S=Snew; res.append((n,len(S),count_cycles(n,S)))
    print(name,res)
