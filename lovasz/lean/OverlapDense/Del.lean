import Dense.TreeLines
import OverlapDense.Leaf

/-! The deletion of two bags in the systems of `Dense.TreeLines`. -/

namespace OverlapDense

open Finset Dense
open ManyNeighbours (bp mem_bp Usable cardU)
open Classical

universe u

variable {P V V' T : Type u} [Fintype P] [Fintype V] [Fintype V'] [Fintype T] {tr : T → Finset P}
  {X X' : Finset P} {bag : P → V} {bag' : P → V'} {m n n' e : ℕ}

/-- Lines through a point that are lost by the deletion. -/
lemma near_del (Γ : GeoL tr m) {φ : V' → V} (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X')
    (hXc : X'.card ≤ X.card + 8)
    (near : ∀ p, p ∉ X → (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤ n) :
    ∀ p, p ∉ X' → (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X' bag' t).card ≤ n + 8 := by
  intro p hp
  have h1 : (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X' bag' t) ⊆
      (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t) ∪
        (X' \ X).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    by_cases h3 : ∃ q ∈ tr t, q ∈ X' ∧ q ∉ X
    · obtain ⟨q, h4, h5⟩ := h3
      exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_sdiff.2 h5, mem_filter.2 ⟨mem_univ _, h1, h4⟩⟩)
    · push Not at h3
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, fun h => h2 ?_⟩)
      have h4 : ∀ q ∈ tr t, q ∉ X' := fun q hq h5 => h.1 q hq (h3 q hq h5)
      exact ⟨h4, fun q hq r hr hqr => h.2 q hq r hr (by rw [← hv q (h4 q hq), ← hv r (h4 r hr), hqr])⟩
  have h2 : ((X' \ X).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤
      (X' \ X).card * 1 := by
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun q hq => ?_)
    rw [card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a1, a2⟩ := mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := mem_filter.1 ht'
    exact Γ.two (fun h => hp (by rw [h]; exact (mem_sdiff.1 hq).1)) a1 a2 a3 a4
  have h3 := card_sdiff_add_card_eq_card hXX
  have h4 := (card_le_card h1).trans (card_union_le _ _)
  have h5 := near p (fun h => hp (hXX h))
  omega

lemma bp_del {φ : V' → V} (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X') (x : V') :
    bp X' bag' x ⊆ bp X bag (φ x) := by
  intro p hp
  obtain ⟨h1, rfl⟩ := mem_bp.1 hp
  exact mem_bp.2 ⟨fun h => h1 (hXX h), (hv p h1).symm⟩

lemma sum_del {φ : V' → V} (hφ : Function.Injective φ)
    (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X') (r : ℕ) :
    ∑ x, ((bp X' bag' x).card - r) ≤ ∑ x, ((bp X bag x).card - r) := by
  refine (sum_le_sum fun x _ => Nat.sub_le_sub_right (card_le_card (bp_del hv hXX x)) r).trans ?_
  rw [← sum_image (s := univ) (g := φ) (f := fun x => (bp X bag x).card - r) hφ.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

/-- **Deletion of two bags** in a system `BagL`. -/
theorem bagL_del (Γ : GeoL tr m)
    (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (hP : 2 * m ≤ Fintype.card P)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : BagL (fun t : {t // Usable tr X bag t} => tr t.1) X bag m n e) (hX : X.card ≤ n)
    {φ : V' → V} (hφ : Function.Injective φ) (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X')
    (hXc : X'.card ≤ X.card + 8) (surj : ∀ x, ∃ p, p ∉ X' ∧ bag' p = x) (hn : n + 8 ≤ n')
    (hm : 10 ^ 30 * n' ≤ m) :
    BagL (fun t : {t // Usable tr X' bag' t} => tr t.1) X' bag' m n' e := by
  have n1 := B.n1
  have near : ∀ p, p ∉ X → (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤ n := by
    intro p hp
    have h1 := B.deg p hp
    rw [cardU (fun t => p ∈ tr t)] at h1
    have h2 := hdeg p
    have h3 : (univ.filter fun t => Usable tr X bag t ∧ p ∈ tr t).card +
        (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card =
        (univ.filter fun t => p ∈ tr t).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext t; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · refine disjoint_left.2 fun t h4 h5 => ?_
        exact (mem_filter.1 h5).2.2 (mem_filter.1 h4).2.1
    omega
  refine toBagL Γ hdeg hP hcut (by omega) hm B.he (by omega) surj (fun x => ?_)
    (fun p hp => (near_del Γ hv hXX hXc near p hp).trans hn)
    ((sum_del hφ hv hXX 1).trans (B.c2.trans (by omega)))
    ((sum_del hφ hv hXX 2).trans (B.c3.trans (by omega)))
  exact (card_le_card (bp_del hv hXX x)).trans (B.H.w14 _).2

end OverlapDense
