import ChainsQ.Lines
import OverlapDense.Del4

/-! The deletion of two bags in the systems of `ChainsQ.Combine`. -/

namespace OddLow

set_option linter.unusedSectionVars false

open Finset HardCase
open Dense (GeoL)
open ManyNeighbours (bp mem_bp Usable cardU Geo SysN)
open ChainsQ (Bags)
open Classical

universe u

variable {P V V' T : Type u} [Fintype P] [Fintype V] [Fintype V'] [Fintype T] {tr : T → Finset P}
  {X X' : Finset P} {bag : P → V} {bag' : P → V'} {m : ℕ}

/-- `ChainsQ.toBags`, with more points to avoid. -/
theorem toBags' (Γ : Geo tr m) (hm : 1000000 ≤ m)
    (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (hP : 2 * m ≤ Fintype.card P)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (hX : X.card ≤ 40) (surj : ∀ x, ∃ p, p ∉ X ∧ bag p = x) (four : ∀ x, (bp X bag x).card ≤ 4)
    (near : ∀ p, p ∉ X → (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤ 50)
    (c2 : ∑ x, ((bp X bag x).card - 1) ≤ 2 * m + 4)
    (c3 : 1000 * ∑ x, ((bp X bag x).card - 2) ≤ 688 * m)
    (c4 : ∑ x, ((bp X bag x).card - 3) ≤ 4) :
    Bags (fun t : {t // Usable tr X bag t} => tr t.1) X bag m := by
  have w1 : ∀ x, 1 ≤ (bp X bag x).card := fun x => by
    obtain ⟨p, hp⟩ := surj x
    exact card_pos.2 ⟨p, mem_bp.2 hp⟩
  have hbv : ∀ (t : {t // Usable tr X bag t}) (x : V), x ∈ (tr t.1).image bag ↔
      ∃ p ∈ bp X bag x, p ∈ tr t.1 := by
    intro t x
    rw [mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, mem_bp.2 ⟨t.2.1 p hp, rfl⟩, hp⟩
    · rintro ⟨p, hp, h⟩; exact ⟨p, h, (mem_bp.1 hp).2⟩
  have degU : ∀ p, p ∉ X → m ≤
      (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card + 50 := by
    intro p hp
    rw [cardU (fun t => p ∈ tr t)]
    have h1 := near p hp
    have h2 : (univ.filter fun t => p ∈ tr t) ⊆ (univ.filter fun t => Usable tr X bag t ∧ p ∈ tr t) ∪
        univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t := by
      intro t ht
      have ht := (mem_filter.1 ht).2
      by_cases h : Usable tr X bag t
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, ht⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ht, h⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [hdeg] at h3
    omega
  have degUle : ∀ p, (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card ≤ m := by
    intro p
    rw [cardU (fun t => p ∈ tr t), ← hdeg p]
    exact card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩
  have bdeg : ∀ x, (univ.filter fun t : {t // Usable tr X bag t} => x ∈ (tr t.1).image bag).card =
      ∑ p ∈ bp X bag x, (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card := by
    intro x
    rw [← card_biUnion]
    · congr 1; ext t
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      exact hbv t x
    · intro p hp q hq hpq
      refine disjoint_left.2 fun t h1 h2 => hpq ?_
      exact t.2.2 p (mem_filter.1 h1).2 q (mem_filter.1 h2).2
        ((mem_bp.1 hp).2.trans (mem_bp.1 hq).2.symm)
  refine ⟨⟨fun t => Γ.card3 _, degUle, fun h h1 h2 h3 h4 => Subtype.ext (Γ.two h h1 h2 h3 h4),
    fun a1 a2 a3 b1 b2 b3 b4 b5 b6 => Subtype.ext (Γ.tri a1 a2 a3 b1 b2 b3 b4 b5 b6)⟩,
    fun t => t.2.1, fun t => t.2.2, degU, ?_, c2, c3, c4⟩
  refine ⟨fun t => ?_, hm, fun x => ⟨w1 x, four x⟩, fun x => ?_, fun x => ?_, fun x y hxy => ?_,
    ?_, fun A h1 h2 => ?_⟩
  · rw [card_image_of_injOn, Γ.card3]
    exact fun p hp q hq h => t.2.2 p hp q hq h
  · rw [bdeg, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => degUle p
  · rw [bdeg]
    have h1 : ∑ p ∈ bp X bag x, m ≤ ∑ p ∈ bp X bag x,
        ((univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card + 50) :=
      sum_le_sum fun p hp => degU p (mem_bp.1 hp).1
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
    linarith
  · have h1 : (univ.filter fun t : {t // Usable tr X bag t} =>
        x ∈ (tr t.1).image bag ∧ y ∈ (tr t.1).image bag).card ≤
        ∑ p ∈ bp X bag x, ∑ q ∈ bp X bag y, (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card := by
      refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
      refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨p, hp, h1⟩ := (hbv t x).1 h1
      obtain ⟨q, hq, h2⟩ := (hbv t y).1 h2
      exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨q, hq,
        mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩⟩)
    refine h1.trans ((sum_le_card_nsmul _ _ (4 * 1) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (four x)))
    refine (sum_le_card_nsmul _ _ 1 fun q hq => ?_).trans (Nat.mul_le_mul_right _ (four y))
    rw [card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a1, a2⟩ := mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := mem_filter.1 ht'
    exact Γ.two (fun h => hxy (by rw [← (mem_bp.1 hp).2, h, (mem_bp.1 hq).2])) a1 a2 a3 a4
  · have h2 : (univ : Finset P) ⊆ X ∪ (univ : Finset V).biUnion (bp X bag) := by
      intro p _
      by_cases h : p ∈ X
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.2 ⟨bag p, mem_univ _, mem_bp.2 ⟨h, rfl⟩⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h6 : ((univ : Finset V).biUnion (bp X bag)).card ≤ Fintype.card V * 4 := by
      rw [← card_univ]
      exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 4 fun x _ => four x)
    rw [card_univ] at h3
    omega
  · -- the cut
    set C := A.biUnion (bp X bag)
    have hbp : ∀ A : Finset V, A.card ≤ (A.biUnion (bp X bag)).card := by
      intro A
      refine (card_le_card (t := (A.biUnion (bp X bag)).image bag) fun x hx => ?_).trans
        card_image_le
      obtain ⟨p, hp⟩ := surj x
      exact mem_image.2 ⟨p, mem_biUnion.2 ⟨x, hx, mem_bp.2 hp⟩, hp.2⟩
    have k1 : A.card ≤ C.card := hbp A
    have k2 : Aᶜ.card ≤ Cᶜ.card := by
      refine (hbp Aᶜ).trans (card_le_card fun p hp => ?_)
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      rw [mem_compl, mem_biUnion]
      rintro ⟨y, hy, hpy⟩
      refine mem_compl.1 hx ?_
      rwa [← (mem_bp.1 hpx).2, (mem_bp.1 hpy).2]
    have h3 := hcut C (by omega) (by omega)
    set Fu := univ.filter fun t : {t // Usable tr X bag t} =>
      (∃ x ∈ (tr t.1).image bag, x ∈ A) ∧ ∃ x ∈ (tr t.1).image bag, x ∉ A
    set W := (univ : Finset V).biUnion fun x => (bp X bag x).offDiag
    have h6 : (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C) ⊆
        (Fu.image Subtype.val ∪ X.biUnion fun p => univ.filter fun t => p ∈ tr t) ∪
          W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t := by
      intro e he
      obtain ⟨-, ⟨p, hp, hpC⟩, q, hq, hqC⟩ := mem_filter.1 he
      by_cases h : ∃ q ∈ tr e, q ∈ X
      · obtain ⟨q, hq, h⟩ := h
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨q, h,
          mem_filter.2 ⟨mem_univ _, hq⟩⟩))
      push Not at h
      by_cases h' : ∃ p ∈ tr e, ∃ q ∈ tr e, bag p = bag q ∧ p ≠ q
      · obtain ⟨p, hp, q, hq, h1, h2⟩ := h'
        exact mem_union_right _ (mem_biUnion.2 ⟨(p, q), mem_biUnion.2 ⟨bag q, mem_univ _,
          mem_offDiag.2 ⟨mem_bp.2 ⟨h p hp, h1⟩, mem_bp.2 ⟨h q hq, rfl⟩, h2⟩⟩,
          mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩)
      push Not at h'
      refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨⟨e, h, h'⟩,
        mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩))
      · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpC
        exact ⟨x, (hbv _ _).2 ⟨p, hpx, hp⟩, hx⟩
      · exact ⟨bag q, mem_image_of_mem _ hq, fun h' => hqC
          (mem_biUnion.2 ⟨_, h', mem_bp.2 ⟨h q hq, rfl⟩⟩)⟩
    have h7 := (card_le_card h6).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) le_rfl))
    have h8 : (X.biUnion fun p => univ.filter fun t => p ∈ tr t).card ≤ 40 * m := by
      refine (card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun q _ => (hdeg q).le)).trans ?_
      exact Nat.mul_le_mul_right _ hX
    have h9 : W.card ≤ 4 * (2 * m + 4) := by
      refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_left 4 c2))
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have h4 := four x
      rw [offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul_right _ h4
    have h10 : (W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t).card ≤
        W.card * 1 := by
      refine card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun s hs => ?_)
      obtain ⟨x, -, hs⟩ := mem_biUnion.1 hs
      rw [card_le_one]
      intro t ht t' ht'
      obtain ⟨-, a1, a2⟩ := mem_filter.1 ht
      obtain ⟨-, a3, a4⟩ := mem_filter.1 ht'
      exact Γ.two (mem_offDiag.1 hs).2.2 a1 a2 a3 a4
    have h11 : 1000000 * m ≤ m * m := Nat.mul_le_mul_right _ hm
    omega

/-- **Deletion of two bags** in a system `Bags`. -/
theorem bags_del (Γ : Geo tr m) (Γ' : GeoL tr m) (hm : 1000000 ≤ m)
    (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (hP : 2 * m ≤ Fintype.card P)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : Bags (fun t : {t // Usable tr X bag t} => tr t.1) X bag m) (hX : X.card ≤ 16)
    (near : ∀ p, p ∉ X → (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤ 20)
    {φ : V' → V} (hφ : Function.Injective φ) (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X')
    (hXc : X'.card ≤ X.card + 8) (surj : ∀ x, ∃ p, p ∉ X' ∧ bag' p = x) :
    Bags (fun t : {t // Usable tr X' bag' t} => tr t.1) X' bag' m := by
  refine toBags' Γ hm hdeg hP hcut (by omega) surj (fun x => ?_)
    (fun p hp => (OverlapDense.near_del Γ' hv hXX hXc near p hp).trans (by norm_num))
    ((OverlapDense.sum_del hφ hv hXX 1).trans B.c2)
    ((Nat.mul_le_mul_left _ (OverlapDense.sum_del hφ hv hXX 2)).trans B.c3)
    ((OverlapDense.sum_del hφ hv hXX 3).trans B.c4)
  exact (card_le_card (OverlapDense.bp_del hv hXX x)).trans (B.H.w14 _).2

end OddLow
