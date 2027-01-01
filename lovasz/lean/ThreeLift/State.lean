import ThreeLift.Good
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! For every factor `k ≠ 1` a state of the middle group for which all bags are good (`THREE_ORDERS.md`, section 7). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes Sys)
open ReflMap (Ch bagC)
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G M Q : Type u} [Group G] [Group M] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {φ : G →* M}
  {D₁ : Subgroup M} {χ₁ : M →* ℤˣ} {π : M →* Q} {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q}
  {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {s : ZMod 2 → M}

section
variable [Fintype G] [Fintype M] [Fintype Q] (S : Down a b c D χ φ D₁ χ₁)
  (T : Sheet (φ a) (φ b) (φ c) D₁ χ₁ π D' χ' g i s)
  (E : Fl (π (φ a)) (π (φ b)) (π (φ c)) D' χ' r n) (R : Ring (π (φ a)) (π (φ b)) (π (φ c)) D' χ' g i neg)
  (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J₁ : Invs (φ a) (φ a * φ b * φ a) (φ c))
  (h₁ : φ a * (φ a * φ b * φ a) * φ a = φ a * φ b * φ a * φ a * (φ a * φ b * φ a))

set_option quotPrecheck false in
/-- the pattern in the middle group -/
local notation "Yd" => (Sheet.pat T E R hn J₁ h₁).sys
set_option quotPrecheck false in
/-- the pattern in the group -/
local notation "Yu" => (Pat.pull (cov J h J₁ h₁) (Sheet.pat T E R hn J₁ h₁)).sys
set_option quotPrecheck false in
/-- the bag of a point -/
local notation "bC" => bagC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg
set_option quotPrecheck false in
/-- the bag of an element of the middle group -/
local notation "bg" => (fun x : M => bagC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (π x : Q ⧸ D'))

include S T E R hn

/-- **The start.** A part of the bags that contains the curve is good for some state, if there is a hexagon in reserve: it has
one point in common with the first hexagon, and its two other points are in no band, off the curve, and not on the first hexagon. -/
theorem start_good_of (hres : ∀ t₀ : M, π t₀ = g 0 * π (φ b) * r →
      ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg ((π t₀ * π (φ a) : Q) : Q ⧸ D') →
      (∀ k, Nb (π (φ a)) D' (g k : Q ⧸ D') ((π t₀ * π (φ a) : Q) : Q ⧸ D')) →
      ∃ t : M, (Yd).Fr t ∧ ((π t : Q ⧸ D') = (π t₀ * π (φ a) : Q) ∨ (π t : Q ⧸ D') = (π t₀ * π (φ b) * π (φ a) : Q)) ∧
        ∀ q : Q ⧸ D', q = (π t * π (φ a) : Q) ∨ q = (π t * π (φ b) * π (φ a) : Q) →
          ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg q ∧
          (∀ q', ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i q q') ∧ q ≠ (π t₀ * π (φ a) : Q) ∧ q ≠ (π t₀ * π (φ b) * π (φ a) : Q))
    {F : Type*} [Field F] [CharP F 2] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    (k2 : k * k ≠ 1) : ∃ (S₀ : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) (st₀ : M → Fin 3), (Yd).Inv st₀ ∧
      (Yd).Sup bg st₀ S₀ ∧ Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg st₀ k S₀ ∧
        bC (g 0 : Q ⧸ D') ∈ S₀ := by
  have O := over_nu S T E R hn J h J₁ h₁
  have B := T.bags E R hn J₁ h₁
  have i2 : (Yd).Inv fun _ => 2 := fun _ _ => ⟨rfl, rfl⟩
  have s2 : ∀ S : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg), (Yd).Sup bg (fun _ => 2) S := fun S x _ h3 =>
    absurd rfl h3
  have on0 : OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (g 0 : Q ⧸ D') := Or.inl ⟨0, rfl⟩
  have hoffC : ∀ {q : Q ⧸ D'}, ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg q → bC q ≠ bC (g 0 : Q ⧸ D') :=
    fun hq h1 => hq ((ReflMap.bagC_on T.H' T.I' T.xa' T.xb' T.xc' E R on0).1 h1)
  by_cases hC : Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg (fun _ => 2) k {bC (g 0 : Q ⧸ D')}
  · exact ⟨_, _, i2, s2 _, hC, rfl⟩
  obtain ⟨t₀, ht₀, hF, htp, hT, hTb, hX, hNb⟩ := T.first_hex E R hn J₁ h₁
  have eα : ∀ t : M, bg ((Yd).α t) = bC ((π t * π (φ a) : Q) : Q ⧸ D') := fun t => congrArg _ (T.pα E R hn J₁ h₁ t)
  have eβ : ∀ t : M, bg ((Yd).β t) = bC ((π t * π (φ b) * π (φ a) : Q) : Q ⧸ D') := fun t =>
    congrArg _ (T.pβ E R hn J₁ h₁ t)
  have h1 : (Yd).One (InC (φ b) (φ c) s i) bg (fun _ => 2) {bC (g 0 : Q ⧸ D')} := fun f fτ fp x y hx hy hxs hys =>
    B.const f fτ (fun z => by
      have e : (Yd).pair (fun _ => 2) z = (Yd).b z := Sys.pair_two rfl
      rw [← e]; exact fp z) x y hx hy (hxs.trans hys.symm)
  have h0 : bg t₀ ∈ ({bC (g 0 : Q ⧸ D')} : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) := by
    change bC (π t₀ : Q ⧸ D') = _; rw [htp]
  have hne : ∀ t : M, (∀ q, ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i ((π t * π (φ a) : Q) : Q ⧸ D') q) →
      ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg ((π t * π (φ a) : Q) : Q ⧸ D') → bg ((Yd).β t) ≠ bg ((Yd).α t) :=
    fun t hb hp h2 => by
      rw [eα, eβ] at h2
      exact T.H'.ne3 (π t) (bag_single T.H' T.I' T.xa' T.xb' T.xc' E R hn hp hb h2).symm
  obtain ⟨k₁, k₂, k₃⟩ := B.step i2 h1 (s2 _) hF h0 (fun h2 => hoffC hT ((eα t₀).symm.trans h2))
    (fun h2 => hoffC hX ((eβ t₀).symm.trans h2))
    fun h2 => absurd h2 (hne t₀ hTb hT)
  obtain ⟨t₁, hF₁, ht₁, hq⟩ := hres t₀ ht₀ hT hNb
  obtain ⟨u1, u2, u3, u4⟩ := hq _ (Or.inl rfl)
  obtain ⟨w1, w2, w3, w4⟩ := hq _ (Or.inr rfl)
  have hnot : ∀ q : Q ⧸ D', ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg q →
      (∀ q', ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i q q') → q ≠ (π t₀ * π (φ a) : Q) → q ≠ (π t₀ * π (φ b) * π (φ a) : Q) →
      bC q ∉ ({bC (g 0 : Q ⧸ D')} ∪ {bg ((Yd).α t₀), bg ((Yd).β t₀)} :
        Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) := by
    intro q h2 h3 h4 h4' h5
    rcases h5 with h5 | h5 | h5
    · exact hoffC h2 h5
    · rw [eα] at h5
      exact h4 (bag_single T.H' T.I' T.xa' T.xb' T.xc' E R hn h2 h3 h5.symm).symm
    · rw [eβ] at h5
      exact h4' (bag_single T.H' T.I' T.xa' T.xb' T.xc' E R hn h2 h3 h5.symm).symm
  have h0' : bg t₁ ∈ ({bC (g 0 : Q ⧸ D')} ∪ {bg ((Yd).α t₀), bg ((Yd).β t₀)} :
      Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) := by
    change bC (π t₁ : Q ⧸ D') ∈ _
    rcases ht₁ with h5 | h5
    · exact Or.inr (Or.inl (by rw [eα, h5]))
    · exact Or.inr (Or.inr (by rw [Set.mem_singleton_iff, eβ, h5]))
  have cu : -χ₁ (t₁ * φ a) = χ₁ t₁ := by rw [map_mul, T.xa, mul_neg_one, neg_neg]
  have cw : -χ₁ (t₁ * φ b * φ a * φ b) = χ₁ t₁ := by simp [T.xa, T.xb]
  have pu : (π (t₁ * φ a) : Q ⧸ D') = ((π t₁ * π (φ a) : Q) : Q ⧸ D') := by rw [map_mul]
  have pw : (π (t₁ * φ b * φ a * φ b) : Q ⧸ D') = ((π t₁ * π (φ b) * π (φ a) : Q) : Q ⧸ D') := by
    rw [T.pt.2 (T.H.pb _)]; simp only [map_mul]
  obtain ⟨st', k₄, k₅, k₆⟩ := Sys.reserve O B k₁ k₃ hF₁ h0' (fun h2 => hnot _ u1 u2 u3 u4 ((eα t₁) ▸ h2))
    (fun h2 => hnot _ w1 w2 w3 w4 ((eβ t₁) ▸ h2)) k0 k₂ (hne t₁ u2 u1).symm
    (by
      rw [show bC (π ((Yd).α t₁) : Q ⧸ D') = _ from eα t₁]
      exact good_single S T E R hn J h J₁ h₁ k0 k1 u1 u2)
    (by
      rw [show bC (π ((Yd).β t₁) : Q ⧸ D') = _ from eβ t₁]
      exact good_single S T E R hn J h J₁ h₁ k0 k1 w1 w2) (k := kap k (χ₁ t₁)) (kap_ne k0 _) (kap_sq k2 _)
    fun u hu f fc ft fb x hx => by
      rcases hu with hu | hu
      · have e1 : u = t₁ * φ a := hu
        have h3 := cut_single S T E R hn J h J₁ h₁ k0 (u := u) (by rw [e1, pu]; exact u1) (by rw [e1, pu]; exact u2)
          fc ft fb hx
        rwa [e1, cu] at h3
      · have e1 : u = t₁ * φ b * φ a * φ b := hu.trans (be J₁ h₁ T.H t₁)
        have h3 := cut_single S T E R hn J h J₁ h₁ k0 (u := u) (by rw [e1, pw]; exact w1)
          (by rw [e1, pw]; exact w2) fc ft fb hx
        rwa [e1, cw] at h3
  exact ⟨_, st', k₄, k₅, k₆, Or.inl (Or.inl rfl)⟩

/-- **The start if there are no bands.** Then the first hexagon is itself the one in reserve. -/
theorem start_good_one (hi : ∀ k, i k = 0) {F : Type*} [Field F] [CharP F 2] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    (k2 : k * k ≠ 1) : ∃ (S₀ : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) (st₀ : M → Fin 3), (Yd).Inv st₀ ∧
      (Yd).Sup bg st₀ S₀ ∧ Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg st₀ k S₀ ∧
        bC (g 0 : Q ⧸ D') ∈ S₀ := by
  have O := over_nu S T E R hn J h J₁ h₁
  have B := T.bags E R hn J₁ h₁
  have i2 : (Yd).Inv fun _ => 2 := fun _ _ => ⟨rfl, rfl⟩
  have s2 : ∀ S : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg), (Yd).Sup bg (fun _ => 2) S := fun S x _ h3 =>
    absurd rfl h3
  have nB : ∀ q q', ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i q q' := by
    rintro q q' ⟨k, j, t, h0, hj, -⟩
    rw [hi k] at hj; omega
  have on0 : OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (g 0 : Q ⧸ D') := Or.inl ⟨0, rfl⟩
  have hoffC : ∀ {q : Q ⧸ D'}, ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg q → bC q ≠ bC (g 0 : Q ⧸ D') :=
    fun hq h1 => hq ((ReflMap.bagC_on T.H' T.I' T.xa' T.xb' T.xc' E R on0).1 h1)
  obtain ⟨t₁, -, hF, htp, hT, hTb, hX, hNb⟩ := T.first_hex E R hn J₁ h₁
  have eα : ∀ t : M, bg ((Yd).α t) = bC ((π t * π (φ a) : Q) : Q ⧸ D') := fun t => congrArg _ (T.pα E R hn J₁ h₁ t)
  have eβ : ∀ t : M, bg ((Yd).β t) = bC ((π t * π (φ b) * π (φ a) : Q) : Q ⧸ D') := fun t =>
    congrArg _ (T.pβ E R hn J₁ h₁ t)
  have h1 : (Yd).One (InC (φ b) (φ c) s i) bg (fun _ => 2) {bC (g 0 : Q ⧸ D')} := fun f fτ fp x y hx hy hxs hys =>
    B.const f fτ (fun z => by
      have e : (Yd).pair (fun _ => 2) z = (Yd).b z := Sys.pair_two rfl
      rw [← e]; exact fp z) x y hx hy (hxs.trans hys.symm)
  have h0 : bg t₁ ∈ ({bC (g 0 : Q ⧸ D')} : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) := by
    change bC (π t₁ : Q ⧸ D') = _; rw [htp]
  have hne : bg ((Yd).β t₁) ≠ bg ((Yd).α t₁) := fun h2 => by
    rw [eα, eβ] at h2
    exact T.H'.ne3 (π t₁) (bag_single T.H' T.I' T.xa' T.xb' T.xc' E R hn hT hTb h2).symm
  have cu : -χ₁ (t₁ * φ a) = χ₁ t₁ := by rw [map_mul, T.xa, mul_neg_one, neg_neg]
  have cw : -χ₁ (t₁ * φ b * φ a * φ b) = χ₁ t₁ := by simp [T.xa, T.xb]
  have pu : (π (t₁ * φ a) : Q ⧸ D') = ((π t₁ * π (φ a) : Q) : Q ⧸ D') := by rw [map_mul]
  have pw : (π (t₁ * φ b * φ a * φ b) : Q ⧸ D') = ((π t₁ * π (φ b) * π (φ a) : Q) : Q ⧸ D') := by
    rw [T.pt.2 (T.H.pb _)]; simp only [map_mul]
  obtain ⟨st', k₄, k₅, k₆⟩ := Sys.reserve O B i2 (s2 _) hF h0 (fun h2 => hoffC hT ((eα t₁).symm.trans h2))
    (fun h2 => hoffC hX ((eβ t₁).symm.trans h2)) k0 h1 hne.symm
    (by
      rw [show bC (π ((Yd).α t₁) : Q ⧸ D') = _ from eα t₁]
      exact good_single S T E R hn J h J₁ h₁ k0 k1 hT (nB _))
    (by
      rw [show bC (π ((Yd).β t₁) : Q ⧸ D') = _ from eβ t₁]
      exact good_single S T E R hn J h J₁ h₁ k0 k1 hX (nB _)) (k := kap k (χ₁ t₁)) (kap_ne k0 _) (kap_sq k2 _)
    fun u hu f fc ft fb x hx => by
      rcases hu with hu | hu
      · have e1 : u = t₁ * φ a := hu
        have h3 := cut_single S T E R hn J h J₁ h₁ k0 (u := u) (by rw [e1, pu]; exact hT) (by rw [e1, pu]; exact nB _)
          fc ft fb hx
        rwa [e1, cu] at h3
      · have e1 : u = t₁ * φ b * φ a * φ b := hu.trans (be J₁ h₁ T.H t₁)
        have h3 := cut_single S T E R hn J h J₁ h₁ k0 (u := u) (by rw [e1, pw]; exact hX)
          (by rw [e1, pw]; exact nB _) fc ft fb hx
        rwa [e1, cw] at h3
  exact ⟨_, st', k₄, k₅, k₆, Or.inl rfl⟩

/-- **All bags are good for some state**, for each factor other than `1`, if a part that contains the curve is. -/
theorem good_state_of {F : Type*} [Field F] [CharP F 2] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    (hst : ∃ (S₀ : Set (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg)) (st₀ : M → Fin 3), (Yd).Inv st₀ ∧
      (Yd).Sup bg st₀ S₀ ∧ Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg st₀ k S₀ ∧
        bC (g 0 : Q ⧸ D') ∈ S₀) : ∃ st : M → Fin 3, (Yd).Inv st ∧
      Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg st k Set.univ := by
  obtain ⟨S₀, st₀, h1, h2, h3, h4⟩ := hst
  have : Finite (Cyl (π (φ a)) (π (φ b)) (π (φ c)) g i neg) := inferInstance
  have hP : ∀ k, bC (g k : Q ⧸ D') = bC (g 0 : Q ⧸ D') := fun k =>
    (ReflMap.bagC_on T.H' T.I' T.xa' T.xb' T.xc' E R (Or.inl ⟨0, rfl⟩)).2 (Or.inl ⟨k, rfl⟩)
  refine Sys.repair_all (over_nu S T E R hn J h J₁ h₁) (T.bags E R hn J₁ h₁) k0 h1 h2 h3
    (fun y hy => ?_) fun U hT hbad v hv => ?_
  · obtain ⟨k, hk⟩ := InC.on T.H' (cv T.H' T.xb' T.xc' E R) (T.inC hy)
    rw [hk, hP]; exact h4
  · obtain ⟨p, rfl⟩ := ReflMap.bagC_surj T.H' T.I' T.xa' T.xb' T.xc' E R v
    have hp : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg p := fun h5 => hv (by
      rw [(ReflMap.bagC_on T.H' T.I' T.xa' T.xb' T.xc' E R (Or.inl ⟨0, rfl⟩)).2 h5]; exact hT h4)
    obtain ⟨q, hq⟩ : ∃ q, Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i p q := by
      by_contra h5
      exact hbad _ hv (good_single S T E R hn J h J₁ h₁ k0 k1 hp fun q hq => h5 ⟨q, hq⟩)
    have hpC : ¬ Cm (π (φ a)) (π (φ b)) (π (φ c)) D' g i p := fun h5 =>
      hbad _ hv (good_triple S T E R hn J h J₁ h₁ k0 k1 h5)
    have hqC : ¬ Cm (π (φ a)) (π (φ b)) (π (φ c)) D' g i q := fun h5 => hbad _ hv (by
      rw [← (ReflMap.ch_iff T.H' T.I' T.xa' T.xb' T.xc' E R hp).2 (Or.inr (Or.inl hq))]
      exact good_triple S T E R hn J h J₁ h₁ k0 k1 h5)
    obtain ⟨x₁, e1, e2, hI⟩ : ∃ x₁ : Q, (x₁ : Q ⧸ D') = p ∧
        ((x₁ * π (φ a) * π (φ b) * π (φ a) : Q) : Q ⧸ D') = q ∧ Inner (π (φ b)) (π (φ c)) g i (x₁ * π (φ a)) := by
      obtain ⟨k, j, t, h0, hj, rfl, rfl⟩ := hq
      cases t
      · refine ⟨_, rfl, ?_, k, j, h0, hj, Or.inl ?_⟩
        · simp only [nb, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, T.H'.aa]
        · simp only [nb, Bool.false_eq_true, ite_false, T.H'.aa]
      · refine ⟨_, rfl, ?_, k, j, h0, hj, Or.inr ?_⟩
        · simp only [nb, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, T.H'.aa, T.H'.bb]
        · simp only [nb, ite_true, T.H'.aa]
    rw [← e1] at hpC hv
    rw [← e2] at hqC
    exact T.pair_hex E R hn J₁ h₁ hI hpC hqC (fun k => by rw [hP]; exact hT h4) hv

/-- The pairs of numbers for which the lift can start: the count gives a hexagon in reserve, or there are no bands, or the
points form an icosahedron, or the turn is short, so that there are few bands. `m` is the order of `bc` in the quotient, `n` the
turn, `L` the number of common neighbours. -/
def Room (m n L : ℕ) : Prop := 4 * L < m + 3 ∨ n = 1 ∨ (m = 5 ∧ n = 2 ∧ L = 2) ∨ 8 * n < m + 2

/-- **All bags are good for some state**, for each factor other than `1`. -/
theorem good_state_sharp {L : ℕ} (hL : ColCommon (π (φ a)) D' L) (hi : ∀ k, i k + 1 = n)
    (hm : Room (orderOf (π (φ c) * π (φ b))) n L) {F : Type*} [Field F] [CharP F 2] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    (k2 : k * k ≠ 1) : ∃ st : M → Fin 3, (Yd).Inv st ∧
      Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg st k Set.univ := by
  refine good_state_of S T E R hn J h J₁ h₁ k0 k1 ?_
  -- points next to neither `P₀` nor `P₁` are not on the first hexagon
  have far : ∀ (t₀ : M) (q : Q ⧸ D'), π t₀ = g 0 * π (φ b) * r →
      (∀ k, Nb (π (φ a)) D' (g k : Q ⧸ D') ((π t₀ * π (φ a) : Q) : Q ⧸ D')) → (∀ k, ¬ Nb (π (φ a)) D' (g k : Q ⧸ D') q) →
      q ≠ (π t₀ * π (φ a) : Q) ∧ q ≠ (π t₀ * π (φ b) * π (φ a) : Q) := fun t₀ q ht₀ h1 h2 =>
    ⟨fun h3 => h2 0 (h3 ▸ h1 0), fun h3 => h2 0 ⟨π t₀ * π (φ b), by
      rw [T.H'.pb, ht₀, mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ (D'.mul_mem T.H'.b_mem E.mem), h3.symm⟩⟩
  rcases hm with hm | hm | ⟨h5, hn2, rfl⟩ | hm
  · refine start_good_of S T E R hn J h J₁ h₁ (fun t₀ ht₀ hp h5 => ?_) k0 k1 k2
    obtain ⟨t, k₁, k₂, k₃⟩ := T.reserve_hex_sharp E R hn J₁ h₁ hL hm hp h5
    exact ⟨t, k₁, Or.inl k₂, fun q hq => ⟨(k₃ q hq).1, (k₃ q hq).2.1, far t₀ q ht₀ h5 (k₃ q hq).2.2⟩⟩
  · exact start_good_one S T E R hn J h J₁ h₁ (fun k => by have := hi k; omega) k0 k1 k2
  · refine start_good_of S T E R hn J h J₁ h₁ (fun t₀ ht₀ _ h6 => ?_) k0 k1 k2
    obtain ⟨t, k₁, k₂, k₃⟩ := T.reserve_five E R hn J₁ h₁ h5 hn2 hL
    exact ⟨t, k₁, Or.inr (by rw [ht₀]; exact k₂), fun q hq =>
      ⟨(k₃ q hq).1, (k₃ q hq).2.1, far t₀ q ht₀ h6 (k₃ q hq).2.2⟩⟩
  · refine start_good_of S T E R hn J h J₁ h₁ (fun t₀ _ hp _ => ?_) k0 k1 k2
    obtain ⟨t, k₁, k₂, k₃⟩ := T.reserve_hex_short E R hn J₁ h₁ hi hm hp ((π t₀ * π (φ b) * π (φ a) : Q) : Q ⧸ D')
    exact ⟨t, k₁, Or.inl k₂, k₃⟩

end

end ThreeRefl
