from rule import *
n=5
base={(5,C) for C in bracelets([1,2,3,4])}
C=[1,2,3]
for i in range(3):
    D=canon_br(C[:i+1]+[5]+C[i+1:])
    print('lift gap',i,D,count_cycles(5,base|{(4,D)}))
# also: what about lifting a different S4 element
for (x,Cp) in [(1,(2,3,4)),(2,(1,3,4)),(3,(1,2,4))]:
    for i in range(3):
        Cl=list(Cp); D=canon_br(Cl[:i+1]+[5]+Cl[i+1:])
        print('x',x,'D',D,count_cycles(5,base|{(x,D)}))
