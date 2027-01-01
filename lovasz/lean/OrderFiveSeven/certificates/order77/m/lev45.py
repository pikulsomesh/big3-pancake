import sys; sys.argv=['x']
from hx import *
l=json.load(open('m/ch45.json'))[0][0]; i,r,_=A[45]; R=rels([WD[i]])+[r]
o=[(w,ct.wd(R,w)) for w,_ in l]; print([len(c) for _,c in o]); json.dump([o],open('m/lev45.json','w'))
