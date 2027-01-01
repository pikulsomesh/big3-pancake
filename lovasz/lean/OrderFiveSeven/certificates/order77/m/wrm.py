# writes Checked/Items77.lean (one side, special pairs, all relations) and Final77.lean
from wrh import *
import re,glob
sys.path.insert(0,OFS+'certificates'); from compact import compact
C_=OFS+'Checked/'; it=lambda k:(A[k][0],LI[R1.index(A[k][1])]); nu=lambda w:'['+', '.join(str('abc'.index(c)) for c in w)+']'
OPEN=eval(sys.argv[1]) if len(sys.argv)>1 else [12,13,44]
ONE=pickle.load(open('m/os.pkl','rb')); L6=pickle.load(open('m/lx6.pkl','rb')); SP=pickle.load(open('m/sp.pkl','rb')); LX5=pickle.load(open('m/lx5.pkl','rb'))
from lx import LX,PER
def Xs(n):
    s=open(C_+f'Loop{n}_X.lean').read(); s=s[s.index(f'def loop{n}_X'):]; s=s[s.index(':= [')+3:s.index('\nend')]
    return [''.join('abc'[i] for i in w) for w in eval(s)]
T1=[2,5,6,10,20,49,3,7,9,12,13,19,24,25,28,36,43,44,18,22,23,34,35,39,52]
FIN=eval(sys.argv[2]) if len(sys.argv)>2 else [38,41,45,50]; OPI=eval(sys.argv[3]) if len(sys.argv)>3 else []; QF=[k for k in (14,) if k not in OPI]; FIN=[k for k in FIN if k not in OPI]; LP1={0:'B3',31:'B3',1:'B4',15:'B4',32:'B4',33:'C2',4:'C4',37:'C4',11:'D4',21:'D4',40:'D4'}
TONE=FIN+QF+[k for k in (46,47) if k not in OPI]+list(LP1)
s='''universe u

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

'''
DY=pickle.load(open('m/dy.pkl','rb')); SP={k:v for k,v in SP.items() if v[0]!='D4' and None not in v[2]}
for n in ('B3','B4','C2','C4'):
    k={'B3':0,'B4':1,'C2':33,'C4':4}[n]; r=A[k][1]; xs=(PER[n][0]*PER[n][1]) if n in PER else {'B3':'bc'*3,'B4':'bc'*4,'C2':'bcbcc'*2}[n]
    X=Xs(n) if n in('C2','C4') else []
    ex='⟨['+',\n'.join(L6[x] for x in X)+'], by decide +kernel⟩' if X else '⟨[], rfl⟩'
    s+=f'''/-- the relation holds for `a, b, c`: a short loop for `b, a, c` -/
theorem rel_{n} (B : Both a b c χ) (h : ev a b c (relW {it(k)[1]}) = 1) : OrderFive.HC a b c := by
  have h1 : ∀ v ∈ [wL {nu(xs)}], ev b a c v = 1 := dr_spec B.O' (R := [swapW (relW {it(k)[1]})]) ⟨{ONE[n]}, by decide +kernel⟩ (ev_swapW' h)
  exact hc_swap (loop_use2 B.O' B.L' B.N.swap (Q := []) loop{n} h1 {ex} h1 (by simp))

'''
# D4: some exceptions give the first relation, the others are impossible
xs='bccc'*4; X=Xs('D4'); wD='wL '+nu(xs); cs=[]
for x in X:
    d=DY[x]
    if d[0]=='ct': cs.append(f'exact (Ct.spec B.O N.swap.swap (R := [{wD}] ++ [{nu(x)}]) (Q := []) (C := {d[1]}) (by decide +kernel) (rel_snoc h1 e) (by simp)).elim'.replace('N.swap.swap','B.N'))
    else:
        rr='swapW (relW 0)' if d[1] else 'relW 0'
        cs.append(f'have h3 := dr_spec B.O (R := [{wD}] ++ [{nu(x)}]) (ws := [{rr}]) ⟨{d[2]}, by decide +kernel⟩ (rel_snoc h1 e) _ List.mem_cons_self\n    '+('rw [ev_swapW] at h3; exact hc_swap (rel_B3 B.swap h3)' if d[1] else 'exact rel_B3 B h3'))
s+=f'''/-- the closed walk with the letters `bccc`, 4 times -/
theorem loopD4_use (B : Both a b c χ) (h1 : ∀ v ∈ [{wD}], ev a b c v = 1) : OrderFive.HC a b c := by
  by_cases hX : ∀ w ∈ loopD4_X, ev a b c w ≠ 1
  · exact loop_hamilton B.O B.L B.N.l loopD4 h1 hX
  push Not at hX
  obtain ⟨w, hw, e⟩ := hX
  simp only [loopD4_X, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with {' | '.join(['rfl']*len(X))}
'''+''.join(f'  · {c}\n' for c in cs)+f'''
theorem rel_D4 (B : Both a b c χ) (h : ev a b c (relW {it(11)[1]}) = 1) : OrderFive.HC a b c :=
  hc_swap (loopD4_use B.swap (dr_spec B.O' (R := [swapW (relW {it(11)[1]})]) ⟨{ONE['D4']}, by decide +kernel⟩ (ev_swapW' h)))

'''
nmi=lambda k:f'item{k}'
import glob as _g
LEV={}
for f in _g.glob('m/lev*.json'): LEV[int(f[5:-5].replace('lev',''))]=json.load(open(f))
wcall=lambda c:f"{'ok2_spec' if '⟩, ⟨' in c else 'WD.spec'} B.O ⟨{c}, by decide +kernel⟩"

LVF=[]
for k in TONE:
    if k in (46,47): continue
    j,i=it(k); s+=f'theorem {nmi(k)} (B : Both a b c χ) (h : Item a b c {j} {i}) : OrderFive.HC a b c := '
    if k in LP1: s+=f'rel_{LP1[k]} B h.r\n\n'
    else:
        f=f"Fin_I{k} B.O B.O' B.L" if k in QF else f'Fin_I{k} B.O ⟨B.L.xa, B.L.xb, B.L.xc⟩ B.L.gen'
        lev=LEV.get(k,[]); t=f'  have h0 := h.rel B.O.I\n'; rr=f'itemR {j} {i}'
        for z,L in enumerate(lev):
            ws='['+', '.join(nu(w) for w,_ in L)+']'; rr0=rr; rr+=f' ++ {ws}'
            for q,(w,c) in enumerate(L):
                st=f'∃ E F : ED, ok2 ({rr0}) {nu(w)} E F = true' if '⟩, ⟨' in c else f'∃ C : WD, C.ok ({rr0}) {nu(w)} = true'
                LVF.append(f'theorem lev{k}_{z}_{q} : {st} := ⟨{c}, by decide +kernel⟩\n\n')
            cl=', '.join(f"({'ok2_spec' if '⟩, ⟨' in c else 'WD.spec'} B.O lev{k}_{z}_{q}) h{z}" for q,(_,c) in enumerate(L))
            t+=f"  have s{z} : ∀ v ∈ {ws}, ev a b c v = 1 := by\n    simp only [List.mem_cons, List.not_mem_nil, or_false]\n    rintro v ({' | '.join(['rfl']*len(L))})\n    exacts [{cl}]\n"
            t+=f'  have h{z+1} := rel_app h{z} s{z}\n'
        s+=f'by\n  have e : Fin_I{k}_R = {rr} := by decide +kernel\n{t}  exact {f} (by rw [e]; exact h{len(lev)})\n\n'
s+='/-- combinations that are settled on one side -/\ndef oneK : List (ℕ × ℕ) := ['+', '.join(str(it(k)) for k in TONE)+f''']
theorem one_side (B : Both a b c χ) {{k : ℕ × ℕ}} (hk : k ∈ oneK) (h : Item a b c k.1 k.2) : OrderFive.HC a b c := by
  simp only [oneK, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with {' | '.join(['rfl']*len(TONE))}
  exacts [{', '.join(nmi(k)+' B h' for k in TONE)}]

'''
spk=[]; SF={}; SW=pickle.load(open('m/spw.pkl','rb')); wcall=lambda c:f"{'ok2_spec' if '⟩, ⟨' in c else 'WD.spec'} B.O ⟨{c}, by decide +kernel⟩"
for (k,l),(n,d,c) in SP.items():
    X=Xs(n) if n in('C2','B7','D4') else []; per={'B3':'bc'*3,'B4':'bc'*4,'C2':'bcbcc'*2,'B7':'bc'*7,'D4':'bccc'*4}[n]
    M=dict(zip(LX.get(n,[]),c)); ex='⟨['+',\n'.join(M[x] for x in X)+'], by decide +kernel⟩' if X else '⟨[], rfl⟩'
    (j,i),(j2,i2)=it(k),it(l); spk.append((k,l))
    SF.setdefault('SpecB' if (k,l)==(9,13) else 'SpecA','') ; SF['SpecB' if (k,l)==(9,13) else 'SpecA']+=f'''theorem pair{k}_{l} (B : Both a b c χ) (h : Item a b c {j} {i}) (h' : Item b a c {j2} {i2}) : OrderFive.HC a b c :=
  loop_use3 B.O B.L B.N (P := pairR {j} {i} {j2} {i2}) (Q := pairQ {j} {j2}) loop{n}
    ({wcall(SW[k,l])} (pair_rel B.O h h')) {ex} (pair_rel B.O h h') (pair_pow B.O h h')

'''
s+='/-- pairs with a short loop -/\ndef loopK : List ((ℕ × ℕ) × (ℕ × ℕ)) := ['+', '.join(f'({it(k)}, {it(l)})' for k,l in spk)+f''']
theorem loop_pairs (B : Both a b c χ) {{k : (ℕ × ℕ) × (ℕ × ℕ)}} (hk : k ∈ loopK) (h : Item a b c k.1.1 k.1.2) (h' : Item b a c k.2.1 k.2.2) :
    OrderFive.HC a b c := by
  simp only [loopK, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with {' | '.join(['rfl']*len(spk))}
  exacts [{', '.join(f"pair{k}_{l} B h h'" for k,l in spk)}]

'''
imp='import OrderFiveSeven.Coset\n'+'\n'.join(f'import OrderFiveSeven.Checked.{x}' for x in ['ItemLev','LoopB3','LoopB4','LoopC2','LoopC4','LoopB7','LoopD4']+[f'Item{k}' for k in (46,47) if k in TONE]+[f'FinI{k}' for k in FIN+QF]+list(SF))
h=H('Combinations of a word and a relation that are settled on one side, and pairs of them with a short loop.','items77.py').replace('import OrderFiveSeven.Impossible',imp)
for n,x in SF.items():
    im='import OrderFiveSeven.Coset\n'+'\n'.join(f'import OrderFiveSeven.Checked.Loop{l}' for l in ('B3','B4','C2','B7') if f' loop{l}\n' in x)
    open(C_+n+'.lean','w').write(compact(H('Pairs of combinations with a short loop.','items77.py').replace('import OrderFiveSeven.Impossible',im)+'open OrderSix PathTheorem HardCase\n\nuniverse u\n\nvariable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}\n\n'+x+'end OrderFiveSeven\n')); print(n,len(x))

LEVS=''.join(LVF)
open(C_+'ItemLev.lean','w').write(compact(H('Relations that follow from a word and a relation.','items77.py').replace('import OrderFiveSeven.Impossible','import OrderFiveSeven.Coset\nimport OrderFiveSeven.Impossible').replace('set_option maxRecDepth 100000','set_option maxRecDepth 100000\nset_option maxHeartbeats 0')+LEVS+'end OrderFiveSeven\n'))
open(C_+'Items77.lean','w').write(compact(h+'open OrderSix PathTheorem HardCase\n\n'+s+'end OrderFiveSeven\n')); print('items',len(s))
# all relations, all keys
last=[]
for i in range(72):
    f=C_+f'Rel77_{i}.lean'; last.append(re.findall(rf'(?m)^theorem (good77_{i}_\d+) :',open(f).read())[-1] if os.path.exists(f) else None)
print('missing',[i for i in range(72) if not last[i]])
hx=sorted(glob.glob(C_+'Hex*.lean')); pr=sorted(glob.glob(C_+'Pair[0-9]*.lean')); names=lambda fs:[x for f in fs for x in re.findall(r'(?m)^theorem (\w+) :',open(f).read())]
HN,PN=names(hx),names(pr); cat=lambda L:' ++ ('.join(x+'K' for x in L)+')'*(len(L)-1)
RK=[i for i in range(72) if i not in(0,7,15,17,27) and last[i]]; OPR=[i for i in range(72) if i not in(0,7,15,17,27) and not last[i]]
t='''universe u

open OrderSix PathTheorem HardCase

/-- the relations with a file of their own -/
def relK : List ℕ := '''+str(RK)+'''

/-- the relations for which no certificate is known -/
def openR : List ℕ := '''+str(OPR)+'''

theorem good77 : ∀ i < 72, i ∉ [0, 7, 15, 17, 27] → i ∉ openR → Good.{u} 16 [] [] [] i := by
  intro i hi h h'
  have key : allN 72 (fun i => [0, 7, 15, 17, 27].any (Nat.beq i) || (openR.any (Nat.beq i) || relK.any (Nat.beq i))) = true := by decide +kernel
  have h1 := allN_spec key hi
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1 | h1
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h1
    exact (h (Nat.eq_of_beq_eq_true e ▸ hx)).elim
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h1
    exact (h' (Nat.eq_of_beq_eq_true e ▸ hx)).elim
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h1
  rw [Nat.eq_of_beq_eq_true e]
  simp only [relK, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with '''+' | '.join(['rfl']*len(RK))+'''
  exacts ['''+', '.join('@'+last[i] for i in RK)+''']

/-- the excluded combinations of a word and a relation -/
def hexK : List (ℕ × ℕ) := '''+cat(HN)+'''
/-- the excluded pairs of combinations -/
def pairK : List ((ℕ × ℕ) × (ℕ × ℕ)) := '''+cat(PN)+f'''

variable {{G : Type u}} [Group G] [Fintype G] [DecidableEq G] {{a b c : G}} {{χ : G →* ℤˣ}}

theorem hex_all (O : OkS a b c 7 7) (N : NoBoth a b c) {{k : ℕ × ℕ}} (hk : k ∈ hexK) : ¬ Item a b c k.1 k.2 := by
  simp only [hexK, List.mem_append] at hk
  rcases hk with {' | '.join(['hk']*len(HN))}
  exacts [{', '.join(f'rows_spec O N {x} hk' for x in HN)}]

theorem pair_all (O : OkS a b c 7 7) (N : NoBoth a b c) {{k : (ℕ × ℕ) × (ℕ × ℕ)}} (hk : k ∈ pairK) (h : Item a b c k.1.1 k.1.2)
    (h' : Item b a c k.2.1 k.2.2) : False := by
  simp only [pairK, List.mem_append] at hk
  rcases hk with {' | '.join(['hk']*len(PN))}
  exacts [{', '.join(f"pairL_spec O N {x} hk h h'" for x in PN)}]

theorem word_all (O : OkS a b c 7 7) (N : NoBoth a b c) {{j : ℕ}} (hj : j ∈ [0, 1, 2, 5, 7, 8]) : ¬ Holds words77 a b c j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [{', '.join(f'word_spec O N word77_{j}' for j in (0,1,2,5,7,8))}]

/-- the combinations that need both sides -/
def twoK : List (ℕ × ℕ) := [{', '.join(str(it(k)) for k in T1)}]
/-- the combinations for which no certificate is known if they hold on one side -/
def openI : List (ℕ × ℕ) := [{', '.join(str(it(k)) for k in OPI)}]
/-- the combinations for which no certificate is known if they hold on both sides -/
def openK : List (ℕ × ℕ) := [{', '.join(str(it(k)) for k in OPEN)}]

/-- what is left open on one side: a relation of `openR`, or a word and a relation of `openI` -/
def Left (a b c : G) : Prop := (∃ i ∈ openR, ev a b c (relW i) = 1) ∨ ∃ k ∈ openI, Item a b c k.1 k.2

def eqP (k k' : ℕ × ℕ) : Bool := Nat.beq k.1 k'.1 && Nat.beq k.2 k'.2
lemma eqP_spec {{k k' : ℕ × ℕ}} (h : eqP k k' = true) : k = k' := by
  rw [eqP, Bool.and_eq_true] at h; exact Prod.ext (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)
lemma any_mem {{k : ℕ × ℕ}} {{L : List (ℕ × ℕ)}} (h : L.any (eqP k) = true) : k ∈ L := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h; rw [eqP_spec e]; exact hx
def inP (k l : ℕ × ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool := L.any fun x => eqP k x.1 && eqP l x.2
lemma inP_mem {{k l : ℕ × ℕ}} {{L : List ((ℕ × ℕ) × (ℕ × ℕ))}} (h : inP k l L = true) : (k, l) ∈ L := by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at e; rw [eqP_spec e.1, eqP_spec e.2]; exact hx

theorem cover1 : (allN 16 fun j => allN 72 fun i => [0, 1, 2, 5, 7, 8].any (Nat.beq j) || (hexK.any (eqP (j, i)) || (oneK.any (eqP (j, i)) ||
    (openI.any (eqP (j, i)) || twoK.any (eqP (j, i)))))) = true := by decide +kernel
theorem cover2 : (twoK.all fun k => twoK.all fun l => (inP k l pairK || inP l k pairK) || ((inP k l loopK || inP l k loopK) ||
    (openK.any (eqP k) && eqP k l))) = true := by decide +kernel

/-- a word with a small number and a relation hold -/
theorem exists_item (B : Both a b c χ) (hbip : (SimpleGraph.mulCayley ({{a, b, c}} : Set G)).IsBipartite) :
    OrderFive.HC a b c ∨ Left a b c ∨ ∃ k ∈ twoK, Item a b c k.1 k.2 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  obtain ⟨hL, h1⟩ := not_or.1 h1
  obtain ⟨i, hi, e⟩ := (exists_relation B.O B.L B.L.gen B.N.l).resolve_left h0
  have hi : i < 72 := lt_of_lt_of_eq hi (by decide +kernel)
  have e : ev a b c (relW i) = 1 := by
    have e1 : rels77.getD i 0 = (tab77.opens.getD i (0, [])).1 := by
      rw [rels77, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases tab77.opens[i]? <;> rfl
    rw [relW, e1]; exact e
  by_cases h5 : i ∈ [0, 7, 15, 17, 27]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl
    exacts [h0 (rel_B3 B e), h0 (rel_B4 B e), h0 (rel_C2 B e), h0 (rel_C4 B e), h0 (rel_D4 B e)]
  have h2 : ∃ j < 16, Holds words77 a b c j := by
    by_contra h2
    push Not at h2
    exact h0 (good77 i hi h5 (fun h => hL (Or.inl ⟨i, h, e⟩)) B.O B.L B.L.gen hbip B.N.l h2 (by simp) (by simp) (by simp) e)
  obtain ⟨j, hj, H⟩ := h2
  have h3 := allN_spec (allN_spec cover1 hj) hi
  simp only [Bool.or_eq_true] at h3
  rcases h3 with h3 | h3 | h3 | h3 | h3
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 h3
    exact word_all B.O B.N hx (Nat.eq_of_beq_eq_true e ▸ H)
  · exact hex_all B.O B.N (any_mem h3) ⟨H, e⟩
  · exact h0 (one_side B (any_mem h3) ⟨H, e⟩)
  · exact hL (Or.inr ⟨_, any_mem h3, ⟨H, e⟩⟩)
  · exact h1 ⟨_, any_mem h3, ⟨H, e⟩⟩

theorem both77 (B : Both a b c χ) (hbip : (SimpleGraph.mulCayley ({{a, b, c}} : Set G)).IsBipartite) :
    OrderFive.HC a b c ∨ Left a b c ∨ Left b a c ∨ ∃ k ∈ openK, Item a b c k.1 k.2 ∧ Item b a c k.1 k.2 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := not_or.1 hne
  obtain ⟨hL, h1⟩ := not_or.1 h1
  obtain ⟨hL', h1⟩ := not_or.1 h1
  have hbip' := hbip
  rw [show ({{a, b, c}} : Set G) = {{b, a, c}} from Set.insert_comm a b {{c}}] at hbip'
  obtain ⟨k, hk, H⟩ := ((exists_item B hbip).resolve_left h0).resolve_left hL
  obtain ⟨l, hl, H'⟩ := ((exists_item B.swap hbip').resolve_left fun h => h0 (hc_swap h)).resolve_left hL'
  have h := List.all_eq_true.1 (List.all_eq_true.1 cover2 k hk) l hl
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | (h | h) | ⟨h, e⟩
  · exact pair_all B.O B.N (inP_mem h) H H'
  · exact pair_all B.O' B.N.swap (inP_mem h) H' H
  · exact h0 (loop_pairs B (inP_mem h) H H')
  · exact h0 (hc_swap (loop_pairs B.swap (inP_mem h) H' H))
  · exact h1 ⟨k, any_mem h, H, (eqP_spec e) ▸ H'⟩

'''
body=f'''/-- **Orders 7 and 7.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1` and `|ac| = |bc| = 7`, the subgroup
`⟨b, c⟩` meets its conjugate by `a` in 1, and `⟨a, c⟩` meets its conjugate by `b` in 1. Then the Cayley graph for `a, b, c` has a
Hamilton cycle, or one side has one of the relations of `openR` or one of the combinations of `openI`, or one of the combinations of
`openK` holds both for `a, b, c` and for `b, a, c`. -/
theorem hamilton_cycle_or_open_7_7 {{G : Type u}} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {{a, b, c}} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7)
    (hfree : ∀ x ∈ Subgroup.closure {{b, c}}, a * x * a ∈ Subgroup.closure {{b, c}} → x = 1)
    (hfree' : ∀ x ∈ Subgroup.closure {{a, c}}, b * x * b ∈ Subgroup.closure {{a, c}} → x = 1) :
    OrderFive.HC a b c ∨ Left a b c ∨ Left b a c ∨ ∃ k ∈ openK, Item a b c k.1 k.2 ∧ Item b a c k.1 k.2 := by
  classical
  have I := invs_of_order ha hb hc hab hac hbc
  have O : OkS a b c 7 7 := ⟨⟨I, h3, hl, hm, hfree⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have h3' : (b * a) ^ 3 = 1 := by
    have : b * a = (a * b)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
    rw [this, inv_pow, h3, inv_one]
  have O' : OkS b a c 7 7 := ⟨⟨invs_of_order hb ha hc hab.symm hbc hac, h3', hm, hl, hfree'⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  by_cases hbip : (SimpleGraph.mulCayley ({{a, b, c}} : Set G)).IsBipartite
  swap
  · exact Or.inl (hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  have c1 := card_dihedral I
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {{b, c}})
  rw [c1] at h1
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {{b, c}})) with hv | hv
  swap
  · refine Or.inl (hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_)
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]; exact hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  obtain ⟨L', -⟩ := loop_swap O O' L hgen
  rcases no_extra O O' L with h | N
  · exact Or.inl h
  rcases no_extra O' O L' with h | N'
  · exact Or.inl (hc_swap h)
  exact both77 ⟨O, O', L, L', ⟨N, N'⟩⟩ hbip

'''
t+=body
imp='\n'.join(['import OrderFiveSeven.Seven','import OrderFiveSeven.Checked.Reasons77','import OrderFiveSeven.Checked.Items77']+[f'import OrderFiveSeven.Checked.{os.path.basename(f)[:-5]}' for f in hx+pr]+[f'import OrderFiveSeven.Checked.Rel77_{i}' for i in RK])
h='''/-! **Orders 7 and 7**: the main theorem. The certificates are in the folder `Checked`; this file puts them together. Written by
`certificates/items77.py`. -/'''
open(OFS+'Final77.lean','w').write(imp+'\n\n'+h+'\n\nset_option maxRecDepth 100000\n\nnamespace OrderFiveSeven\n\n'+t+'end OrderFiveSeven\n\n#print axioms OrderFiveSeven.hamilton_cycle_or_open_7_7\n')
ks=json.load(open('m/pairs.json')) if os.path.exists('m/pairs.json') else []
S={tuple(x) for x in ks}|set(spk)
print('uncovered',[(k,l) for a_,k in enumerate(T1) for l in T1[a_:] if (k,l) not in S and (l,k) not in S])
