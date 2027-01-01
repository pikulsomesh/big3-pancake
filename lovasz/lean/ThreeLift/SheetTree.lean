import ThreeLift.SheetBag
import ReflTiny.Nice
import Graphic.Main
import Straight.Join

/-! One circle for the pattern with one copy of the curve: the tree of hexagons of the quotient, lifted
(`THREE_ORDERS.md`, section 7). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o const_coset adj3)
open ReflMap (Ch bagC TU ta Us)
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {M Q : Type u} [Group M] [Group Q] {a b c : M} {D : Subgroup M} {χ : M →* ℤˣ} {π : M →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  {s : ZMod 2 → M}

section
variable [Fintype M] [Fintype Q] (T : Sheet a b c D χ π D' χ' g i s)
  (E : Fl (π a) (π b) (π c) D' χ' r n) (R : Ring (π a) (π b) (π c) D' χ' g i neg) (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (hJ : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include T E R hn

set_option quotPrecheck false in
/-- the bag of a point -/
local notation "bC" => bagC (π a) (π b) (π c) D' g i neg
set_option quotPrecheck false in
/-- the hexagons off the curve, in the quotient -/
local notation "TT" => TU (trh (π a) (π b) D') bC

/-- **From a tree of hexagons of the quotient to one circle** for one copy of the curve. -/
theorem Sheet.state_of_tree {S : Finset TT} [Fintype (Cyl (π a) (π b) (π c) g i neg)]
    (hS : IsForest (ta (trh (π a) (π b) D') bC) S)
    (hcard : 2 * S.card + 1 = Fintype.card (Cyl (π a) (π b) (π c) g i neg)) :
    ∃ st : M → Fin 3, (T.pat E R hn J hJ).sys.Inv st ∧ (T.pat E R hn J hJ).sys.OC (InC b c s i) st := by
  have H := T.H'
  have W := T.pat E R hn J hJ
  let fl : TT → M := fun t => Function.surjInv T.surj t.1.out
  have hfl : ∀ t, π (fl t) = t.1.out := fun t => Function.surjInv_eq T.surj _
  have hrep : ∀ t, hx (π a) (π b) (π (fl t)) = t.1 := fun t => by rw [hfl]; exact QuotientGroup.out_eq' t.1
  have htri : ∀ t : TT, trh (π a) (π b) D' t.1 = tri (π a) (π b) D' (π (fl t)) :=
    fun t => by rw [← trh_hx H, hrep]
  have htv : ∀ t, ta (trh (π a) (π b) D') bC t =
      {bC (π (fl t) : Q ⧸ D'), bC ((π (fl t) * π a : Q) : Q ⧸ D'), bC ((π (fl t) * π b * π a : Q) : Q ⧸ D')} :=
    fun t => by
    ext A
    rw [ta, htri]
    simp only [tri, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  have hm := (Graphic.isMatching_iff_isForest (𝕜 := ZMod 2) htv S).2 hS
  -- the hexagons of the tree are free
  have hin : ∀ t : TT, ∀ x : M, hx (π a) (π b) (π x) = hx (π a) (π b) (π (fl t)) → ¬ InC b c s i x := fun t x hx' h => by
    have h1 := ReflMap.us_free H T.I' T.xa' T.xb' T.xc' E R (e := π (fl t)) (by rw [hrep]; exact t.2) (π x)
      ((hx_iff H).2 hx')
    rw [ShortChains.col_c H (cv H T.xb' T.xc' E R) (T.inC h)] at h1
    exact T.I'.ac h1.symm
  have hfree : ∀ t, Free (hexes3 J hJ) (InC b c s i) (fl t) := fun t => by
    refine ⟨hin t _ rfl, hin t _ ?_, hin t _ ?_, hin t _ ?_⟩
    · rw [al, map_mul, hx_a H]
    · rw [be J hJ T.H]; simp only [map_mul]; rw [hx_b H, hx_a H, hx_b H]
    · rw [oo J hJ T.H, map_mul, hx_b H]
  have hinj : Set.InjOn fl S := fun t _ t' _ h => Subtype.ext (by rw [← hrep t, ← hrep t', h])
  have hFr : ∀ x ∈ S.image fl, W.sys.Fr x := fun x hx' => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx'
    exact hfree t
  obtain ⟨T', hT1, hT2, hT3⟩ := W.sys.exists_reps (S.image fl) hFr
  have hTF : ∀ t ∈ T', W.sys.Fr t := fun t ht => hFr t (hT1 ht)
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => CharTwo.sub_eq_add x y
  have bα : ∀ t, bC (π (fl t * a) : Q ⧸ D') = bC ((π (fl t) * π a : Q) : Q ⧸ D') := fun t => by rw [map_mul]
  have bβ : ∀ t, bC (π (fl t * b * a * b) : Q ⧸ D') = bC ((π (fl t) * π b * π a : Q) : Q ⧸ D') := fun t => by
    simp only [map_mul]; rw [H.pb]
  -- they are independent
  have htest : ∀ k : Cyl (π a) (π b) (π c) g i neg, W.sys.Test (fun _ => 0) 0
      (fun x => if bC (π x : Q ⧸ D') = k then 1 else 0) := fun k => by
    refine ⟨fun x => ?_, fun x => ?_, fun x _ => by simp⟩
    · change (if bC (π (x * c) : Q ⧸ D') = k then (1 : ZMod 2) else 0) + _ = _
      rw [T.pt.2 (pc T.H x)]; simp
    · change (if bC (π (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x) : Q ⧸ D') = k then (1 : ZMod 2)
          else 0) + _ = _
      rw [T.bag_base E R hn J hJ]; simp
  have hind : W.sys.Indep (fun _ => 0) T' := by
    refine Straight.indep_of_matching (RingHom.id (ZMod 2)) hm hinj
      (fun k : Cyl (π a) (π b) (π c) g i neg => LinearMap.proj k) (fun u hu => funext hu)
      (fun k x => if bC (π x : Q ⧸ D') = k then 1 else 0) (fun _ => 0) htest
      (fun t _ k => ?_) (fun t _ k => ?_) hT1
    · have e1 : W.sys.α (fl t) = fl t * a := rfl
      simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub, RingHom.id_apply,
        e1, bα, eq_comm]
    · have e1 : W.sys.β (fl t) = fl t * b * a * b := be J hJ T.H (fl t)
      simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub, RingHom.id_apply,
        e1, bβ, eq_comm]
  -- they connect all bags
  have hcl : classes (joinS (ta (trh (π a) (π b) D') bC) (S : Set TT)) = 1 := by
    rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
  have hone := Straight.Sys.oc_on hTF hT3 hind (P := InC b c s i) fun f hτ hb hf x y hx' hy' => ?_
  · obtain ⟨st, h1, h2, -⟩ := Straight.Sys.exists_state (Y := W.sys)
      (fun x (h : Free (hexes3 J hJ) (InC b c s i) x) => h.1) (Straight.Sys.inv_on hTF) hone
    exact ⟨st, h1, h2⟩
  · have hsubs := (Nat.card_eq_one_iff_unique.1 hcl).1
    have hbag : ∀ x y, ¬ InC b c s i x → ¬ InC b c s i y → bC (π x : Q ⧸ D') = bC (π y : Q ⧸ D') → f x = f y :=
      fun x y h1 h2 h3 => T.const_bag E R hn J hJ hτ hb h1 h2 h3
    have hne : ∀ A : Cyl (π a) (π b) (π c) g i neg, ∃ z : M, ¬ InC b c s i z ∧ bC (π z : Q ⧸ D') = A := fun A => by
      obtain ⟨p, rfl⟩ := ReflMap.bagC_surj H T.I' T.xa' T.xb' T.xc' E R A
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨z, rfl⟩ := T.surj z
      by_cases h1 : OnC (π a) (π b) (π c) D' g i neg (π z : Q ⧸ D')
      · refine ⟨s 0 * b, T.ends_b E R hn ⟨0, Or.inl rfl⟩, ?_⟩
        rw [T.pt.2 (T.H.pb _), T.lift]
        exact (ReflMap.bagC_on H T.I' T.xa' T.xb' T.xc' E R h1).2 (Or.inl ⟨0, rfl⟩)
      · exact ⟨z, fun h => h1 (T.on E R hn h), rfl⟩
    let Rl : Setoid (Cyl (π a) (π b) (π c) g i neg) :=
      { r := fun A B => ∀ x y, ¬ InC b c s i x → ¬ InC b c s i y →
          bC (π x : Q ⧸ D') = A → bC (π y : Q ⧸ D') = B → f x = f y
        iseqv := by
          refine ⟨fun A x y h1 h2 h3 h4 => hbag x y h1 h2 (h3.trans h4.symm),
            fun h x y h1 h2 h3 h4 => (h y x h2 h1 h4 h3).symm, fun {A B C} h h1 x y h2 h3 h4 h5 => ?_⟩
          obtain ⟨z, hz, hz'⟩ := hne B
          exact (h x z h2 hz h4 hz').trans (h1 z y hz h3 hz' h5) }
    have hle : joinS (ta (trh (π a) (π b) D') bC) (S : Set TT) ≤ Rl := by
      refine Setoid.eqvGen_le ?_
      rintro A B ⟨t, ht, hA, hB⟩
      -- `f` is constant on the hexagon of `t`
      obtain ⟨w, hw, hts⟩ := hT2 (fl t) (Finset.mem_image_of_mem _ ht)
      have hw' := hTF w hw
      have hc : ∀ z ∈ W.sys.hex w, f z = f w := by
        obtain ⟨k1, k2⟩ := hf w hw
        intro z hz
        have hbα := hb (W.sys.α w)
        have hbβ := hb (W.sys.β w)
        rw [Straight.Sys.bα hw'] at hbα
        rw [Straight.Sys.bβ hw'] at hbβ
        rcases W.sys.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact k1
        · exact k2
        · rw [hbα, k1]
        · rw [hbβ, k2]
        · exact hb w
      have hF := hfree t
      have hval : ∀ C ∈ ta (trh (π a) (π b) D') bC t, ∃ z, ¬ InC b c s i z ∧ bC (π z : Q ⧸ D') = C ∧ f z = f w := by
        intro C hC
        rw [htv t] at hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact ⟨fl t, hF.1, rfl, hc _ hts⟩
        · exact ⟨fl t * a, hF.2.1, bα t, hc _ (Straight.Sys.hex_α hw' hts)⟩
        · refine ⟨(hexes3 J hJ).β (fl t), hF.2.2.1, ?_, hc _ (Straight.Sys.hex_β hw' hts)⟩
          rw [be J hJ T.H, bβ]
      obtain ⟨z, hz, hz1, hz2⟩ := hval A hA
      obtain ⟨y', hy, hy1, hy2⟩ := hval B hB
      intro x y h1 h2 h3 h4
      rw [hbag x z h1 hz (h3.trans hz1.symm), hbag y y' h2 hy (h4.trans hy1.symm), hz2, hy2]
    exact hle (Quotient.exact (Subsingleton.elim
      (Quotient.mk _ (bC (π x : Q ⧸ D'))) (Quotient.mk _ (bC (π y : Q ⧸ D'))))) x y hx' hy' rfl rfl

end

end ThreeRefl
