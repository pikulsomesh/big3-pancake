# writes Checked/FinI46, FinI47: the two relations of an accepted group follow
import sys; sys.argv=['x']
from wrh import *
LIMS={46:(300000,),47:(1000000,)}
it=lambda k:(A[k][0],LI[R1.index(A[k][1])]); nu=lambda w:'['+', '.join(str('abc'.index(c)) for c in w)+']'
import importlib; sys.path.insert(0,OFS+'certificates'); import compact
for k in (46,47):
    i,r,_=A[k]; R=rels([WD[i]])+[r]; j,i2=it(k); s=''
    for n in (2457,8738):
        c=ct.wd(R,ct.cyc(n),LIMS[k]); print(k,n,c and len(c),flush=True)
        s+=f'theorem item{k}_{n} : ∃ C : WD, C.ok (itemR {j} {i2}) (cyc (dig {n})) = true := ⟨{c}, by decide +kernel⟩\n\n'
    s=f'''import OrderFiveSeven.Coset
import OrderFiveSeven.Checked.Fin2457_8738

/-! A word and a relation from which the two relations of an accepted finite group follow. Written by `certificates/items77.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

open OrderSix PathTheorem HardCase

universe u

'''+s+f'''theorem item{k} {{G : Type u}} [Group G] [Fintype G] [DecidableEq G] {{a b c : G}} {{χ : G →* ℤˣ}} (B : Both a b c χ) (h : Item a b c {j} {i2}) :
    OrderFive.HC a b c := by
  have e : Fin_2457_8738_R = [cyc (dig 2457), cyc (dig 8738)] := by decide +kernel
  exact Fin_2457_8738 B.O ⟨B.L.xa, B.L.xb, B.L.xc⟩ B.L.gen (by rw [e]; exact WD.spec2 B.O item{k}_2457 item{k}_8738 (h.rel B.O.I))

end OrderFiveSeven

#print axioms OrderFiveSeven.item{k}
'''
    open(OFS+f'Checked/Item{k}.lean','w').write(compact.compact(s))
