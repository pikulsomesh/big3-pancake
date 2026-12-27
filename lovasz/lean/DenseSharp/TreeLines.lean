import DenseSharp.TreeNumbers
import Dense.TreeLines

/-! From all lines to the lines that meet three different bags. The loss of a point is the number of its
lines that are not usable. -/

namespace DenseSharp

universe u

set_option linter.unusedSectionVars false

open Finset Dense
open ManyNeighbours (bp mem_bp Usable cardU)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n e r S : ℕ}

/-- the number of lines at a point that are not usable -/
noncomputable def lo (tr : T → Finset P) (X : Finset P) (bag : P → V) (p : P) : ℕ :=
  (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card

/-- The lines that are not usable, counted at all points off `X`. -/
lemma sum_lo (Γ : GeoL tr m) {u : ℕ}
    (hu : (univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t).card ≤ u) :
    ∑ p ∈ univ.filter (fun p => p ∉ X), lo tr X bag p ≤ 2 * (X.card * m) + 3 * u ∧
      (univ.filter fun t => ¬ Usable tr X bag t).card ≤ X.card * m + u := by
  set U₁ := univ.filter fun t => ∃ p ∈ tr t, p ∈ X with hU₁
  set U₂ := univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t
  have h1 : U₁.card ≤ X.card * m := by
    refine le_trans (card_le_card (t := X.biUnion fun p => univ.filter fun t => p ∈ tr t) ?_) ?_
    · intro t ht
      obtain ⟨-, p, h1, h2⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨p, h2, mem_filter.2 ⟨mem_univ _, h1⟩⟩
    · exact card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun p _ => Γ.deg p)
  have h2 : (univ.filter fun t => ¬ Usable tr X bag t) ⊆ U₁ ∪ U₂ := by
    intro t ht
    by_cases h : ∃ p ∈ tr t, p ∈ X
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · push Not at h
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 ht).2⟩)
  have h3 : (univ.filter fun t => ¬ Usable tr X bag t).card ≤ U₁.card + U₂.card :=
    (card_le_card h2).trans (card_union_le _ _)
  refine ⟨?_, by omega⟩
  -- at most two points off `X` on a line that meets `X`
  have h4 : ∑ p ∈ univ.filter (fun p => p ∉ X), lo tr X bag p ≤
      ∑ t ∈ U₁ ∪ U₂, ((tr t).filter fun p => p ∉ X).card := by
    simp only [lo, card_filter _ (tr _)]
    have : ∀ p : P, (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤
        ∑ t ∈ U₁ ∪ U₂, if p ∈ tr t then 1 else 0 := by
      intro p
      rw [← card_filter]
      refine card_le_card fun t ht => ?_
      obtain ⟨-, h5, h6⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h2 (mem_filter.2 ⟨mem_univ _, h6⟩), h5⟩
    refine (sum_le_sum fun p _ => this p).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← card_filter, ← card_filter]
    refine card_le_card fun p hp => ?_
    obtain ⟨h5, h6⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨h6, (mem_filter.1 h5).2⟩
  have h5 : ∑ t ∈ U₁, ((tr t).filter fun p => p ∉ X).card ≤ U₁.card * 2 := by
    refine sum_le_card_nsmul _ _ 2 fun t ht => ?_
    obtain ⟨-, p, h5, h6⟩ := mem_filter.1 ht
    have h7 : (tr t).filter (fun p => p ∉ X) ⊆ (tr t).erase p := fun q hq => by
      obtain ⟨h8, h9⟩ := mem_filter.1 hq
      exact mem_erase.2 ⟨fun h => h9 (h ▸ h6), h8⟩
    have h8 := card_le_card h7
    rwa [card_erase_of_mem h5, Γ.card3] at h8
  have h6 : ∑ t ∈ U₂, ((tr t).filter fun p => p ∉ X).card ≤ U₂.card * 3 :=
    sum_le_card_nsmul _ _ 3 fun t _ => (card_le_card (filter_subset _ _)).trans (Γ.card3 t).le
  have h7 : ∑ t ∈ U₁ ∪ U₂, ((tr t).filter fun p => p ∉ X).card ≤
      ∑ t ∈ U₁, ((tr t).filter fun p => p ∉ X).card +
        ∑ t ∈ U₂, ((tr t).filter fun p => p ∉ X).card := by
    rw [← sum_union_inter]; exact Nat.le_add_right _ _
  omega

/-- **The usable lines form a system as in `BagS`.** -/
theorem toBagS (Γ : GeoL tr m)
    (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (hP : 2 * m ≤ Fintype.card P)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (hm : 1000000 ≤ m) (hn : 100 * n ≤ m) (hrS : 300 * (4 * r + 2 * S + 2000) ≤ m)
    (hS : 100 * S ≤ m) (he : e ≤ 3 * m)
    (hX : 1000 * X.card ≤ m) (surj : ∀ x, ∃ p, p ∉ X ∧ bag p = x)
    (four : ∀ x, (bp X bag x).card ≤ 4)
    (near : ∀ p, p ∉ X → lo tr X bag p ≤ n)
    (loss : ∑ p ∈ univ.filter (fun p => p ∉ X), lo tr X bag p ≤ 2 * r * m)
    (c2 : ∑ x, ((bp X bag x).card - 1) ≤ e + 3 * S)
    (c3 : ∑ x, ((bp X bag x).card - 2) ≤ 2 * S) :
    BagS (fun t : {t // Usable tr X bag t} => tr t.1) X bag (lo tr X bag) m n e r S := by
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
  have degU : ∀ p, m ≤
      (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card + lo tr X bag p := by
    intro p
    rw [cardU (fun t => p ∈ tr t)]
    have h1 : (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card = lo tr X bag p := rfl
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
  refine ⟨⟨fun t => Γ.card3 _, degUle, fun h h1 h2 h3 h4 => Subtype.ext (Γ.two h h1 h2 h3 h4)⟩,
    fun t => t.2.1, fun t => t.2.2,
    fun p _ => degU p, near, loss, ?_, hrS, hS, c2, he, c3⟩
  refine ⟨fun t => ?_, hm, hn, fun x => ⟨w1 x, four x⟩, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x y hxy => ?_, ?_, fun A h1 h2 => ?_⟩
  · rw [card_image_of_injOn, Γ.card3]
    exact fun p hp q hq h => t.2.2 p hp q hq h
  · rw [bdeg, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => degUle p
  · rw [bdeg]
    have h1 : ∑ p ∈ bp X bag x, m ≤ ∑ p ∈ bp X bag x,
        ((univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card + lo tr X bag p) :=
      sum_le_sum fun p _ => degU p
    rwa [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at h1
  · rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p hp => near p (mem_bp.1 hp).1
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
      intro t₀ ht₀
      obtain ⟨-, ⟨p, hp, hpC⟩, q, hq, hqC⟩ := mem_filter.1 ht₀
      by_cases h : ∃ q ∈ tr t₀, q ∈ X
      · obtain ⟨q, hq, h⟩ := h
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨q, h,
          mem_filter.2 ⟨mem_univ _, hq⟩⟩))
      push Not at h
      by_cases h' : ∃ p ∈ tr t₀, ∃ q ∈ tr t₀, bag p = bag q ∧ p ≠ q
      · obtain ⟨p, hp, q, hq, h1, h2⟩ := h'
        exact mem_union_right _ (mem_biUnion.2 ⟨(p, q), mem_biUnion.2 ⟨bag q, mem_univ _,
          mem_offDiag.2 ⟨mem_bp.2 ⟨h p hp, h1⟩, mem_bp.2 ⟨h q hq, rfl⟩, h2⟩⟩,
          mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩)
      push Not at h'
      refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨⟨t₀, h, h'⟩,
        mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩))
      · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpC
        exact ⟨x, (hbv _ _).2 ⟨p, hpx, hp⟩, hx⟩
      · exact ⟨bag q, mem_image_of_mem _ hq, fun h' => hqC
          (mem_biUnion.2 ⟨_, h', mem_bp.2 ⟨h q hq, rfl⟩⟩)⟩
    have h7 := (card_le_card h6).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) le_rfl))
    have h8 : (X.biUnion fun p => univ.filter fun t => p ∈ tr t).card ≤ X.card * m := by
      exact (card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun q _ => (hdeg q).le)).trans (le_of_eq (smul_eq_mul _ _))
    have h9 : W.card ≤ 4 * (e + 3 * S) := by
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
    have h12 : 1000 * X.card * m ≤ m * m := Nat.mul_le_mul_right _ hX
    rw [mul_assoc] at h12
    omega

end DenseSharp
