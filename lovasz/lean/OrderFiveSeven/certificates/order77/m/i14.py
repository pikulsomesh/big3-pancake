import sys; n=int(sys.argv[1]); sys.argv=['x']
from hx import *
import re
sys.path.insert(0,'/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/certificates')
import fin as FM
R=FM.MORE['I14']; s=open('/home/claude/big3-pancake/lovasz/lean/OrderFiveSeven/Checked/FinI14.lean').read()
g=lambda nm:''.join('abc'[i] for i in eval(re.search(rf'def {nm} : List ℕ := (\[.*?\])',s)[1]))
import re
xs,z=g('Fin_I14_xs'),g('Fin_I14_z'); W=[x+z+x+z for x in 'abc']+[''.join('a'+y for y in xs)+z]
t=time.time(); c=ct.wd(R,W[n],(300000,1000000,3000000)); print(n,len(W[n]),c and len(c),round(time.time()-t))
