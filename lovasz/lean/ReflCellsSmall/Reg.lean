import ReflCellsSmall.Tet

/-! Regions, for points in two cells. -/

namespace ReflCellsSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflCells (cut star mt mem_star mem_mt)
open Classical

variable {P V : Type u} [Fintype P] [Fintype V]

/-- The conditions on points and cells. -/
structure Tet (𝓚 : Finset (Finset P)) : Prop extends Tw 𝓚 where
  cut2 : ∀ A : Finset P, 2 ≤ A.card → 2 ≤ Aᶜ.card → 10 ≤ cut 𝓚 A
  cut5 : ∀ A : Finset P, 5 ≤ A.card → 5 ≤ Aᶜ.card → 13 ≤ cut 𝓚 A

/-- The conditions on the bags. -/
structure Bg (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) : Prop where
  surj : Function.Surjective bag
  C2 : 2 ≤ C.card
  C4 : C.card = 2 ∨ C.card = 4 ∧ C ∈ 𝓚
  Cb : ∀ p ∈ C, ∀ q, bag q = bag p ↔ q ∈ C
  pr : ∀ p q, p ≠ q → bag p = bag q → p ∉ C → p ∈ M ∧ ∃ κ ∈ 𝓚, p ∈ κ ∧ q ∈ κ ∧ ∃ c ∈ C, c ∈ κ
  le2 : ∀ p, p ∉ C → ∀ q q', q ≠ p → q' ≠ p → bag q = bag p → bag q' = bag p → q = q'
  mt : ∀ p ∈ M, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p
  few : M.card ≤ 4

variable {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P}

section
variable (H : Tet 𝓚)
include H

lemma Tet.pairs (A : Finset P) {𝓛 : Finset (Finset P)} (hL : 𝓛 ⊆ 𝓚) :
    ∑ κ ∈ 𝓛, (κ ∩ A).card * ((κ ∩ A).card - 1) ≤ A.card * (A.card - 1) := by
  have e : ∀ B : Finset P, B.card * (B.card - 1) = B.offDiag.card := fun B => by
    rw [offDiag_card, Nat.mul_sub_one]
  rw [e A, sum_congr rfl fun κ _ => e (κ ∩ A), ← card_biUnion]
  · refine card_le_card fun x hx => ?_
    obtain ⟨κ, -, h⟩ := mem_biUnion.1 hx
    simp only [mem_offDiag, mem_inter] at h ⊢
    exact ⟨h.1.2, h.2.1.2, h.2.2⟩
  · intro κ hκ κ' hκ' hne
    rw [Function.onFun, disjoint_left]
    intro x h h'
    simp only [mem_offDiag, mem_inter] at h h'
    exact hne (H.one κ (hL hκ) κ' (hL hκ') _ _ h.2.2 h.1.1 h.2.1.1 h'.1.1 h'.2.1.1)

lemma Tet.card_star (p : P) : 5 ≤ (star 𝓚 p).card := by
  obtain ⟨κ₁, κ₂, n, e⟩ := card_eq_two.1 (H.d3 p)
  obtain ⟨a1, a2⟩ := mem_filter.1 (by rw [e]; simp : κ₁ ∈ 𝓚.filter fun κ => p ∈ κ)
  obtain ⟨b1, b2⟩ := mem_filter.1 (by rw [e]; simp : κ₂ ∈ 𝓚.filter fun κ => p ∈ κ)
  have h1 : κ₁ ∪ κ₂ ⊆ star 𝓚 p := union_subset (fun q hq => mem_star.2 ⟨κ₁, a1, a2, hq⟩) fun q hq => mem_star.2 ⟨κ₂, b1, b2, hq⟩
  have h2 := card_le_card h1
  have h3 := card_union_add_card_inter κ₁ κ₂
  have h4 := H.inter_le a1 b1 n
  rw [H.c4 _ a1, H.c4 _ b1] at h3
  omega

/-- **A region**: cells that meet `A` are in `A ∪ S`. -/
lemma Tet.region {A S : Finset P} (h0 : A.Nonempty) (hd : Disjoint A S) (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S) :
    (5 ≤ Aᶜ.card → 6 ≤ ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card) ∧ (2 ≤ Aᶜ.card → 4 ≤ ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card) := by
  have e4 : ∀ κ ∈ mt 𝓚 A, (κ ∩ A).card + (κ ∩ S).card = 4 := fun κ hκ => by
    rw [← H.c4 κ (mem_mt.1 hκ).1, ← card_union_of_disjoint, ← inter_union_distrib_left, inter_eq_left.2 (hcl κ hκ)]
    exact hd.mono inter_subset_right inter_subset_right
  have off : ∀ κ ∈ 𝓚, κ ∉ mt 𝓚 A → (κ ∩ A).card = 0 := fun κ hκ h => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    exact h (mem_mt.2 ⟨hκ, p, (mem_inter.1 hp).1, (mem_inter.1 hp).2⟩)
  have hsub : mt 𝓚 A ⊆ 𝓚 := filter_subset _ _
  have h1 : ∑ κ ∈ mt 𝓚 A, (κ ∩ A).card = 2 * A.card := by
    rw [← H.sum_card A]
    exact sum_subset hsub off
  have h2 := sum_congr rfl e4
  rw [sum_add_distrib, h1, sum_const, smul_eq_mul] at h2
  have hpos := card_pos.2 h0
  by_cases h4 : A.card ≤ 4
  · have h3 : ∑ κ ∈ mt 𝓚 A, 4 * (κ ∩ A).card ≤ ∑ κ ∈ mt 𝓚 A, ((κ ∩ A).card * ((κ ∩ A).card - 1) + 6) := by
      refine sum_le_sum fun κ hκ => ?_
      have := e4 κ hκ
      generalize (κ ∩ A).card = x at *
      have : x ≤ 4 := by omega
      interval_cases x <;> omega
    rw [← mul_sum, h1, sum_add_distrib, sum_const, smul_eq_mul] at h3
    have h5 := H.pairs A hsub
    generalize A.card = x at *
    interval_cases x <;> omega
  · have h5 : cut 𝓚 A ≤ 3 * ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card := by
      rw [cut, ← sum_subset hsub fun κ hκ h => by rw [off κ hκ h, zero_mul], mul_sum]
      refine sum_le_sum fun κ hκ => ?_
      have := e4 κ hκ
      generalize (κ ∩ A).card = x at *
      have : x ≤ 4 := by omega
      interval_cases x <;> omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := H.cut5 A (by omega) h; omega
    · have := H.cut2 A (by omega) h; omega

/-- The set outside a region is large, if it has a point that is not in `S`. -/
lemma Tet.out_card {A S : Finset P} (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S) {z : P} (hz : z ∉ A) (hz' : z ∉ S) :
    5 ≤ Aᶜ.card := by
  have : star 𝓚 z ⊆ Aᶜ := fun q hq => by
    obtain ⟨κ, h1, h2, h3⟩ := mem_star.1 hq
    rw [mem_compl]
    intro h
    rcases mem_union.1 (hcl κ (mem_mt.2 ⟨h1, q, h3, h⟩) h2) with h | h
    exacts [hz h, hz' h]
  exact (H.card_star z).trans (card_le_card this)

/-- **Separation.** No set of at most three bags separates a region from `C`. -/
lemma Tet.sep (K : Bg 𝓚 bag C M) {A S : Finset P} (h0 : A.Nonempty) (hd : Disjoint A S)
    (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S) (hA : ∀ c ∈ C, c ∉ A) (hS : ∀ c ∈ C, c ∉ S) (h3 : (S.image bag).card ≤ 3) : False := by
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by have := K.C2; omega : 0 < C.card)
  have h6 := (H.region h0 hd hcl).1 (H.out_card hcl (hA c₀ hc₀) (hS c₀ hc₀))
  have hms : mt 𝓚 A ⊆ 𝓚 := filter_subset _ _
  have hM : ∑ κ ∈ mt 𝓚 A, (κ ∩ (S ∩ M)).card ≤ (S ∩ M).card := by
    have h1 := H.sum_card (S ∩ M)
    rw [← sum_sdiff hms] at h1
    have h2 : S ∩ M ⊆ (𝓚 \ mt 𝓚 A).biUnion fun κ => κ ∩ (S ∩ M) := by
      intro p hp
      obtain ⟨p1, p2⟩ := mem_inter.1 hp
      obtain ⟨p3, q, q1, q2⟩ := K.mt p p2
      obtain ⟨-, κ, k1, k2, k3, c, hc, hc'⟩ := K.pr p q q1.symm q2.symm p3
      refine mem_biUnion.2 ⟨κ, mem_sdiff.2 ⟨k1, fun h => ?_⟩, mem_inter.2 ⟨k2, hp⟩⟩
      rcases mem_union.1 (hcl κ h hc') with h | h
      exacts [hA c hc h, hS c hc h]
    have h3 := (card_le_card h2).trans card_biUnion_le
    omega
  have hsplit : ∀ κ : Finset P, (κ ∩ S).card = (κ ∩ (S ∩ M)).card + (κ ∩ (S \ M)).card := by
    intro κ
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    · rw [disjoint_left]; intro x h h'
      simp only [mem_inter, mem_sdiff] at h h'; tauto
  have h1 := H.sum_card (S \ M)
  rw [← sum_sdiff hms] at h1
  have h2 : (S ∩ M).card + 2 * (S \ M).card ≤ 6 := by
    have e1 : (S ∩ M).card ≤ 2 * ((S ∩ M).image bag).card := by
      refine card_le_mul_card_image _ _ fun v hv => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      by_contra h
      push Not at h
      have h1 : 1 < (((S ∩ M).filter fun q => bag q = bag p).erase p).card := by
        have h2 : p ∈ (S ∩ M).filter fun q => bag q = bag p := mem_filter.2 ⟨hp, rfl⟩
        rw [card_erase_of_mem h2]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h1
      simp only [mem_erase, mem_filter] at hx hy
      exact hxy (K.le2 p (fun h => hS p h (mem_inter.1 hp).1) x y hx.1 hy.1 hx.2.2 hy.2.2)
    have e2 : ((S \ M).image bag).card = (S \ M).card := by
      refine card_image_of_injOn fun p hp q hq e => ?_
      by_contra hne
      obtain ⟨p1, p2⟩ := mem_sdiff.1 (mem_coe.1 hp)
      exact p2 (K.pr p q hne e fun h => hS p h p1).1
    have e3 : Disjoint ((S ∩ M).image bag) ((S \ M).image bag) := by
      rw [disjoint_left]; intro v h h'
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      obtain ⟨q, hq, e⟩ := mem_image.1 h'
      obtain ⟨q1, q2⟩ := mem_sdiff.1 hq
      exact q2 (K.pr q p (fun h => q2 (h ▸ (mem_inter.1 hp).2)) e fun h => hS q h q1).1
    have e4 : (S ∩ M).image bag ∪ (S \ M).image bag ⊆ S.image bag :=
      union_subset (image_subset_image inter_subset_left) (image_subset_image sdiff_subset)
    have e5 := card_le_card e4
    rw [card_union_of_disjoint e3] at e5
    omega
  rw [sum_congr rfl fun κ _ => hsplit κ, sum_add_distrib] at h6
  have h4 : ∑ κ ∈ 𝓚 \ mt 𝓚 A, (κ ∩ (S \ M)).card = 0 := by omega
  rw [sum_eq_zero_iff] at h4
  have up : mt 𝓚 (A ∪ (S \ M)) ⊆ mt 𝓚 A := by
    intro κ hκ
    obtain ⟨k1, p, k2, k3⟩ := mem_mt.1 hκ
    by_contra hno
    rcases mem_union.1 k3 with h | h
    · exact hno (mem_mt.2 ⟨k1, p, k2, h⟩)
    · have := card_eq_zero.1 (h4 κ (mem_sdiff.2 ⟨k1, hno⟩))
      rw [eq_empty_iff_forall_notMem] at this
      exact this p (mem_inter.2 ⟨k2, h⟩)
  have cl' : ∀ κ ∈ mt 𝓚 (A ∪ (S \ M)), κ ⊆ (A ∪ (S \ M)) ∪ (S ∩ M) := by
    intro κ hκ p hp
    have := hcl κ (up hκ) hp
    simp only [mem_union, mem_inter, mem_sdiff] at this ⊢
    tauto
  have hd' : Disjoint (A ∪ (S \ M)) (S ∩ M) := by
    rw [disjoint_left] at hd ⊢
    intro x h h'
    simp only [mem_union, mem_inter, mem_sdiff] at h h'
    rcases h with h | h
    exacts [hd h h'.1, h.2 h'.2]
  have h7 := (H.region (h0.mono subset_union_left) hd' cl').1 (H.out_card cl' (z := c₀) (fun h => by
    rcases mem_union.1 h with h | h
    exacts [hA c₀ hc₀ h, hS c₀ hc₀ (mem_sdiff.1 h).1]) fun h => hS c₀ hc₀ (mem_inter.1 h).1)
  have h8 : ∑ κ ∈ mt 𝓚 (A ∪ (S \ M)), (κ ∩ (S ∩ M)).card ≤ ∑ κ ∈ mt 𝓚 A, (κ ∩ (S ∩ M)).card := sum_le_sum_of_subset up
  have h9 := (card_le_card (inter_subset_right : S ∩ M ⊆ M)).trans K.few
  omega

end

end ReflCellsSmall
