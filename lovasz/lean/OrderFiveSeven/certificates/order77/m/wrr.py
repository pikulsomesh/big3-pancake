# writes Checked/Reasons77.lean: every relation (pair) assumed not to hold gives a Hamilton cycle; six words are impossible without them
from wrh import *
Z=pickle.load(open('m/rz.pkl','rb')); Z[(15163,40349)]=('15163_40349',None)
if (Z[(22359,40349)][0]=='8774'): pass
QU={'819_1911','1365_1911','819_3003','2457_3003'}   # through a quotient
use=sorted({c for k,v in Z.items() if isinstance(k,tuple) for c in [v[0]] if c not in('one','two')})
nm=lambda r:'re_'+'_'.join(map(str,r))
s=''
def call(c,h): return f"Fin_{c} O O' L ({h})" if c in QU else f"Fin_{c} O ⟨L.xa, L.xb, L.xc⟩ L.gen ({h})"
for r,(c,z) in [(k,v) for k,v in Z.items() if isinstance(k,tuple)]:
    R='['+', '.join(f'cyc (dig {n})' for n in r)+']'
    s+=f"theorem {nm(r)} (O : OkS a b c 7 7) (O' : OkS b a c 7 7) (L : HardCase.Loop a b c χ) (h : ∀ v ∈ {R}, OrderSix.ev a b c v = 1) : OrderFive.HC a b c :=\n  "
    Rs=f'.one {r[0]}' if len(r)==1 else f'.two ({r[0]}, {r[1]})'
    if c=='one': s+=f'famOne_ok O L (R := {Rs}) (by simp [famOne]) h'
    elif c=='two': s+=f'famTwo_ok O L L.gen (R := {Rs}) (by simp [famTwo]) h'
    elif z is None: s+=call(c,'fun v hv => h v (by simpa [Fin_%s_R] using hv)'%c if 0 else f'by have e : Fin_{c}_R = {R} := by decide +kernel\n             rw [e]; exact h')
    else: s+=call(c,f'dr_spec O ⟨{z}, by decide +kernel⟩ h')
    s+='\n\n'
r1=[r for r in Z if isinstance(r,tuple) and len(r)==1]; one=[(n,) for n in ct.extra]; two=[tuple(p) for p in ct.extraP]
s+=f'''/-- **Every relation and every pair of relations that is assumed not to hold gives a Hamilton cycle.** -/
theorem no_extra (O : OkS a b c 7 7) (O' : OkS b a c 7 7) (L : HardCase.Loop a b c χ) : OrderFive.HC a b c ∨ NoExtra a b c extra77 extraP77 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  refine h1 ⟨fun n hn e => h0 ?_, fun p hp e1 e2 => h0 ?_⟩
  · have h : ∀ v ∈ [cyc (dig n)], OrderSix.ev a b c v = 1 := fun v hv => by rw [List.mem_singleton.1 hv]; exact e
    simp only [extra77, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with {' | '.join(['rfl']*len(one))}
    exacts [{', '.join(nm(r)+" O O' L h" for r in one)}]
  · have h : ∀ v ∈ [cyc (dig p.1), cyc (dig p.2)], OrderSix.ev a b c v = 1 := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl; exacts [e1, e2]
    simp only [extraP77, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {' | '.join(['rfl']*len(two))}
    exacts [{', '.join(nm(r)+" O O' L h" for r in two)}]

'''
for j in (0,2,5,7,1,8):
    s+=f'theorem word77_{j} : ∃ C : Ct, C.ok [words77.getD {j} []] (tRel (words77.getD {j} [])) = true := ⟨{Z[j]}, by decide +kernel⟩\n\n'
imp='import OrderFiveSeven.Impossible\nimport OrderFiveSeven.FamilyTwo\nimport OrderFiveSeven.Checked.FamilyOne\n'+'\n'.join(f'import OrderFiveSeven.Checked.Fin{c}' for c in use)
t=H('The assumed relations give finite groups or the two families; six words are impossible without these relations.','reasons77.py').replace('import OrderFiveSeven.Impossible',imp)
open(OFS+'Checked/Reasons77.lean','w').write(t+'universe u\n\nvariable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}\n\n'+s+'end OrderFiveSeven\n')
print(len(s),use)
