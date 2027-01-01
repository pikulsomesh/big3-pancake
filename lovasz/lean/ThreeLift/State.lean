import ThreeLift.Good
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! For every factor `k ≠ 1` a state of the quotient for which all bags are good (`THREE_ORDERS.md`, section 7). -/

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

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G] [Fintype Q] (S : Down a b c D χ π D' χ')
  (E : Fl (π a) (π b) (π c) D' χ' r n) (R : Ring (π a) (π b) (π c) D' χ' g i neg) (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J' : Invs (π a) (π a * π b * π a) (π c))
  (h' : π a * (π a * π b * π a) * π a = π a * π b * π a * π a * (π a * π b * π a))

set_option quotPrecheck false in
/-- the pattern in the quotient -/
local notation "Yd" => (pat S.H' S.xb' S.xc' E R hn J' h').sys
set_option quotPrecheck false in
/-- the pattern in the group -/
local notation "Yu" => (Pat.pull (cov J h J' h') (pat S.H' S.xb' S.xc' E R hn J' h')).sys
set_option quotPrecheck false in
/-- the bag of a point -/
local notation "bC" => bagC (π a) (π b) (π c) D' g i neg
set_option quotPrecheck false in
/-- the bag of an element of the quotient -/
local notation "bg" => (fun x : Q => bagC (π a) (π b) (π c) D' g i neg (x : Q ⧸ D'))

include S E R hn

/-- **The start.** A part of the bags that contains the curve is good for some state. -/
theorem start_good (ho : Odd (Nat.card π.ker)) {L : ℕ} (hL : ColCommon (π a) D' L)
    (hm : 4 * L < orderOf (π c * π b)) {F : Type*} [Field F] [CharP F 2] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    (k2 : k * k ≠ 1) : ∃ (S₀ : Set (Cyl (π a) (π b) (π c) g i neg)) (st₀ : Q → Fin 3), (Yd).Inv st₀ ∧
      (Yd).Sup bg st₀ S₀ ∧ Sys.Good Yu π (fun x => nu b c π * x) (InC (π b) (π c) g i) bg st₀ k S₀ ∧
        bC (g 0 : Q ⧸ D') ∈ S₀ := by
  have O := over_nu S E R hn J h J' h' ho
  have B := bags S.H' S.I' S.xa' S.xb' S.xc' E R hn J' h'
  have i2 : (Yd).Inv fun _ => 2 := fun _ _ => ⟨rfl, rfl⟩
  have s2 : ∀ S : Set (Cyl (π a) (π b) (π c) g i neg), (Yd).Sup bg (fun _ => 2) S := fun S x _ h3 => absurd rfl h3
  have on0 : OnC (π a) (π b) (π c) D' g i neg (g 0 : Q ⧸ D') := Or.inl ⟨0, rfl⟩
  have hoffC : ∀ {q : Q ⧸ D'}, ¬ OnC (π a) (π b) (π c) D' g i neg q → bC q ≠ bC (g 0 : Q ⧸ D') := fun hq h1 =>
    hq ((ReflMap.bagC_on S.H' S.I' S.xa' S.xb' S.xc' E R on0).1 h1)
  by_cases hC : Sys.Good Yu π (fun x => nu b c π * x) (InC (π b) (π c) g i) bg (fun _ => 2) k {bC (g 0 : Q ⧸ D')}
  · exact ⟨_, _, i2, s2 _, hC, rfl⟩
  obtain ⟨t₀, hF, htp, hT, hTb, hX, hNb⟩ := first_hex S.H' S.xb' S.xc' E R hn J' h'
  have eα : ∀ t : Q, bg ((Yd).α t) = bC ((t * π a : Q) : Q ⧸ D') := fun t => rfl
  have eβ : ∀ t : Q, bg ((Yd).β t) = bC ((t * π b * π a : Q) : Q ⧸ D') := fun t => by
    have e1 : (Yd).β t = t * π b * π a * π b := be J' h' S.H' t
    rw [e1]; exact congrArg _ (S.H'.pb _)
  have h1 : (Yd).One (InC (π b) (π c) g i) bg (fun _ => 2) {bC (g 0 : Q ⧸ D')} := fun f fτ fp x y hx hy hxs hys =>
    B.const f fτ (fun z => by
      have e : (Yd).pair (fun _ => 2) z = (Yd).b z := Sys.pair_two rfl
      rw [← e]; exact fp z) x y hx hy (hxs.trans hys.symm)
  have h0 : bg t₀ ∈ ({bC (g 0 : Q ⧸ D')} : Set (Cyl (π a) (π b) (π c) g i neg)) := by
    change bC (t₀ : Q ⧸ D') = _; rw [htp]
  have hne : ∀ t : Q, (∀ q, ¬ Bd (π a) (π b) (π c) D' g i ((t * π a : Q) : Q ⧸ D') q) →
      ¬ OnC (π a) (π b) (π c) D' g i neg ((t * π a : Q) : Q ⧸ D') → bg ((Yd).β t) ≠ bg ((Yd).α t) :=
    fun t hb hp h2 => by
      rw [eα, eβ] at h2
      exact S.H'.ne3 t (bag_single S.H' S.I' S.xa' S.xb' S.xc' E R hn hp hb h2).symm
  obtain ⟨k₁, k₂, k₃⟩ := B.step i2 h1 (s2 _) hF h0 (fun h2 => hoffC hT ((eα t₀).symm.trans h2))
    (fun h2 => hoffC hX ((eβ t₀).symm.trans h2))
    fun h2 => absurd h2 (hne t₀ hTb hT)
  obtain ⟨t₁, hF₁, ht₁, hq⟩ := reserve_hex S.H' S.xb' S.xc' E R hn J' h' hL hm hT hNb
  obtain ⟨u1, u2, u3⟩ := hq _ (Or.inl rfl)
  obtain ⟨w1, w2, w3⟩ := hq _ (Or.inr rfl)
  have hnot : ∀ q : Q ⧸ D', ¬ OnC (π a) (π b) (π c) D' g i neg q → (∀ q', ¬ Bd (π a) (π b) (π c) D' g i q q') →
      (∀ k, ¬ Nb (π a) D' (g k : Q ⧸ D') q) →
      bC q ∉ ({bC (g 0 : Q ⧸ D')} ∪ {bg ((Yd).α t₀), bg ((Yd).β t₀)} : Set (Cyl (π a) (π b) (π c) g i neg)) := by
    intro q h2 h3 h4 h5
    rcases h5 with h5 | h5 | h5
    · exact hoffC h2 h5
    · rw [eα] at h5
      have h6 := bag_single S.H' S.I' S.xa' S.xb' S.xc' E R hn h2 h3 h5.symm
      exact h4 0 (h6 ▸ hNb 0)
    · rw [eβ] at h5
      have h6 := bag_single S.H' S.I' S.xa' S.xb' S.xc' E R hn h2 h3 h5.symm
      exact h4 0 ⟨t₀ * π b, by rw [S.H'.pb, htp], h6⟩
  have h0' : bg t₁ ∈ ({bC (g 0 : Q ⧸ D')} ∪ {bg ((Yd).α t₀), bg ((Yd).β t₀)} :
      Set (Cyl (π a) (π b) (π c) g i neg)) := by
    refine Or.inr (Or.inl ?_)
    change bC (t₁ : Q ⧸ D') = bg ((Yd).α t₀)
    rw [eα, ht₁]
  have cu : -χ' (t₁ * π a) = χ' t₁ := by rw [map_mul, S.xa', mul_neg_one, neg_neg]
  have cw : -χ' (t₁ * π b * π a * π b) = χ' t₁ := by simp [S.xa', S.xb']
  obtain ⟨st', k₄, k₅, k₆⟩ := Sys.reserve O B k₁ k₃ hF₁ h0' (fun h2 => hnot _ u1 u2 u3 ((eα t₁) ▸ h2))
    (fun h2 => hnot _ w1 w2 w3 ((eβ t₁) ▸ h2)) k0 k₂ (hne t₁ u2 u1).symm
    (by rw [show bC (((Yd).α t₁ : Q) : Q ⧸ D') = _ from eα t₁]; exact good_single S E R hn J h J' h' k0 k1 u1 u2)
    (by rw [show bC (((Yd).β t₁ : Q) : Q ⧸ D') = _ from eβ t₁]; exact good_single S E R hn J h J' h' k0 k1 w1 w2) (k := kap k (χ' t₁)) (kap_ne k0 _) (kap_sq k2 _)
    fun u hu f fc ft fb x hx => by
      rcases hu with hu | hu
      · have e1 : u = t₁ * π a := hu
        have h3 := cut_single S E R hn J h J' h' k0 (u := u) (by rw [e1]; exact u1) (by rw [e1]; exact u2) fc ft fb hx
        rwa [e1, cu] at h3
      · have e1 : u = t₁ * π b * π a * π b := hu.trans (be J' h' S.H' t₁)
        have h3 := cut_single S E R hn J h J' h' k0 (u := u) (by rw [e1, S.H'.pb]; exact w1)
          (by rw [e1, S.H'.pb]; exact w2) fc ft fb hx
        rwa [e1, cw] at h3
  exact ⟨_, st', k₄, k₅, k₆, Or.inl (Or.inl rfl)⟩

/-- **All bags are good for some state**, for each factor other than `1`. -/
theorem good_state (ho : Odd (Nat.card π.ker)) {L : ℕ} (hL : ColCommon (π a) D' L)
    (hm : 4 * L < orderOf (π c * π b)) {F : Type*} [Field F] [CharP F 2] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    (k2 : k * k ≠ 1) : ∃ st : Q → Fin 3, (Yd).Inv st ∧
      Sys.Good Yu π (fun x => nu b c π * x) (InC (π b) (π c) g i) bg st k Set.univ := by
  obtain ⟨S₀, st₀, h1, h2, h3, h4⟩ := start_good S E R hn J h J' h' ho hL hm k0 k1 k2
  have : Finite (Cyl (π a) (π b) (π c) g i neg) := inferInstance
  have hP : ∀ k, bC (g k : Q ⧸ D') = bC (g 0 : Q ⧸ D') := fun k =>
    (ReflMap.bagC_on S.H' S.I' S.xa' S.xb' S.xc' E R (Or.inl ⟨0, rfl⟩)).2 (Or.inl ⟨k, rfl⟩)
  refine Sys.repair_all (over_nu S E R hn J h J' h' ho) (bags S.H' S.I' S.xa' S.xb' S.xc' E R hn J' h') k0 h1 h2 h3
    (fun y hy => ?_) fun T hT hbad v hv => ?_
  · obtain ⟨k, hk⟩ := InC.on S.H' (cv S.H' S.xb' S.xc' E R) hy
    change bC (y : Q ⧸ D') ∈ S₀
    rw [hk, hP]; exact h4
  · obtain ⟨p, rfl⟩ := ReflMap.bagC_surj S.H' S.I' S.xa' S.xb' S.xc' E R v
    have hp : ¬ OnC (π a) (π b) (π c) D' g i neg p := fun h5 => hv (by
      rw [(ReflMap.bagC_on S.H' S.I' S.xa' S.xb' S.xc' E R (Or.inl ⟨0, rfl⟩)).2 h5]; exact hT h4)
    obtain ⟨q, hq⟩ : ∃ q, Bd (π a) (π b) (π c) D' g i p q := by
      by_contra h5
      exact hbad _ hv (good_single S E R hn J h J' h' k0 k1 hp fun q hq => h5 ⟨q, hq⟩)
    have hpC : ¬ Cm (π a) (π b) (π c) D' g i p := fun h5 => hbad _ hv (good_triple S E R hn J h J' h' ho k0 k1 h5)
    have hqC : ¬ Cm (π a) (π b) (π c) D' g i q := fun h5 => hbad _ hv (by
      rw [← (ReflMap.ch_iff S.H' S.I' S.xa' S.xb' S.xc' E R hp).2 (Or.inr (Or.inl hq))]
      exact good_triple S E R hn J h J' h' ho k0 k1 h5)
    obtain ⟨x₁, e1, e2, hI⟩ : ∃ x₁ : Q, (x₁ : Q ⧸ D') = p ∧ ((x₁ * π a * π b * π a : Q) : Q ⧸ D') = q ∧
        Inner (π b) (π c) g i (x₁ * π a) := by
      obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := hq
      cases s
      · refine ⟨_, rfl, ?_, k, j, h0, hj, Or.inl ?_⟩
        · simp only [nb, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, S.H'.aa]
        · simp only [nb, Bool.false_eq_true, ite_false, S.H'.aa]
      · refine ⟨_, rfl, ?_, k, j, h0, hj, Or.inr ?_⟩
        · simp only [nb, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, S.H'.aa, S.H'.bb]
        · simp only [nb, ite_true, S.H'.aa]
    rw [← e1] at hpC hv
    rw [← e2] at hqC
    exact pair_hex S.H' S.I' S.xa' S.xb' S.xc' E R hn J' h' hI hpC hqC (fun k => by rw [hP]; exact hT h4) hv

end

end ThreeRefl
