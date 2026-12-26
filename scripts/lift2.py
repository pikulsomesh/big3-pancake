from rule import *
import itertools
def lifts(x,E,n):
    E=list(E); return sorted({canon_br(E[:i+1]+[n]+E[i+1:]) for i in range(len(E))})
n=5
base={(5,C) for C in bracelets([1,2,3,4])}
# all level-4 gluings (x,E) with E bracelet on [4]\{x}
for x in range(1,5):
    E=tuple(e for e in range(1,5) if e!=x)
    L=lifts(x,E,n)
    for k in (1,2,3):
        for sub in itertools.combinations(L,k):
            c=count_cycles(n,base|{(x,D) for D in sub})
            print('x',x,'E',E,'lifts',sub,'cycles',c)
