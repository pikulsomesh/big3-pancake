# single pair files: wrp1.py NAME k l FILE
import sys; nm,k,l,fn=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; sys.argv=['x']
from wrh import *
sys.path.insert(0,OFS+'certificates'); from compact import compact
it=lambda k:(A[k][0],LI[R1.index(A[k][1])]); z=ct.co(open(fn).read().strip())
s=H('A word is a power of `t` and a relation holds on each side: certificates that this is impossible.','pairs77.py')+f'''def {nm}_0K : List ((ℕ × ℕ) × (ℕ × ℕ)) := [({it(k)}, {it(l)})]
theorem {nm}_0 : ∃ cs, pairsOk {nm}_0K cs = true := ⟨[
{z}], by decide +kernel⟩

end OrderFiveSeven
'''
open(OFS+f'Checked/{nm}.lean','w').write(compact(s)); print(nm,len(s))
