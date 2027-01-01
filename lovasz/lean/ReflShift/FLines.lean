import ReflShift.FContra
import ReflBlow.TwLines

/-! From all lines to the lines that avoid `X` and meet three different bags. Lines through the additional points
`J` stay. -/

namespace ReflShift.F

universe u

set_option linter.unusedSectionVars false

open Finset
open ManyNeighbours (bp mem_bp Usable cardU)
open OddSharp (GeoL)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X J : Finset P} {bag : P → V} {m n d : ℕ}

/-- **The usable lines form a system as in `BagJ`.** -/
theorem toBagJ (Γ : GeoL tr m)
    (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (hP : m ≤ Fintype.card P)
    (hcut : ∀ C : Finset P, m ≤ 16 * C.card → m ≤ 16 * Cᶜ.card →
      m * m ≤ 18 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (hm : 11532 ≤ m) (hnm : 63 * n ≤ 10 * m) (hX : 2 * X.card + 12 ≤ d) (hXm : X.card ≤ 55) (hJm : 40 * J.card ≤ m)
    (surj : ∀ x, ∃ p, p ∉ X ∪ J ∧ bag p = x) (two : ∀ x, (bp (X ∪ J) bag x).card ≤ 2)
    (one : ∀ x, ((J \ X).filter fun p => bag p = x).card ≤ 1)
    (half : ∀ x, 2 * ((J \ X).filter fun p => bag p = x).card ≤ (bp (X ∪ J) bag x).card)
    (near : ∀ p, p ∉ X ∪ J → (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤ n)
    (h9 : ((univ : Finset V).biUnion fun x => (bp X bag x).offDiag).card ≤ 2 * (2 * m)) :
    BagJ (fun t : {t // Usable tr X bag t} => tr t.1) X J bag m n d := by
  have w1 : ∀ x, 1 ≤ (bp (X ∪ J) bag x).card := fun x => by
    obtain ⟨p, hp⟩ := surj x
    exact card_pos.2 ⟨p, mem_bp.2 hp⟩
  have fib : ∀ x, (bp X bag x).card = (bp (X ∪ J) bag x).card + ((J \ X).filter fun p => bag p = x).card := by
    intro x
    rw [← card_union_of_disjoint]
    · congr 1; ext p
      simp only [mem_bp, mem_union, mem_filter, mem_sdiff]
      tauto
    · refine disjoint_left.2 fun p h1 h2 => ?_
      exact (mem_bp.1 h1).1 (mem_union_right _ (mem_sdiff.1 (mem_filter.1 h2).1).1)
  have three : ∀ x, (bp X bag x).card ≤ 3 := fun x => by
    have := two x; have := one x; rw [fib]; omega
  have hbv : ∀ (t : {t // Usable tr X bag t}) (x : V), x ∈ (tr t.1).image bag ↔
      ∃ p ∈ bp X bag x, p ∈ tr t.1 := by
    intro t x
    rw [mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, mem_bp.2 ⟨t.2.1 p hp, rfl⟩, hp⟩
    · rintro ⟨p, hp, h⟩; exact ⟨p, h, (mem_bp.1 hp).2⟩
  have degU : ∀ p, p ∉ X ∪ J → m ≤
      (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card + n := by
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
  set W := (univ : Finset V).biUnion fun x => (bp X bag x).offDiag
  have h10 : (W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t).card ≤
      W.card := by
    -- a pair of points of one bag is counted twice
    have h1 : (W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t).card * 2 ≤
        ∑ t : T, (W.filter fun s => s.1 ∈ tr t ∧ s.2 ∈ tr t).card := by
      refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t)))
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      obtain ⟨⟨p, q⟩, hs, ht⟩ := mem_biUnion.1 ht
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      obtain ⟨x, -, hs'⟩ := mem_biUnion.1 hs
      obtain ⟨h3, h4, h5⟩ := mem_offDiag.1 hs'
      refine one_lt_card.2 ⟨(p, q), mem_filter.2 ⟨hs, h1, h2⟩, (q, p), mem_filter.2 ⟨mem_biUnion.2 ⟨x, mem_univ _,
        mem_offDiag.2 ⟨h4, h3, h5.symm⟩⟩, h2, h1⟩, fun h => h5 (Prod.mk.inj h).1⟩
    have h2 : ∑ t : T, (W.filter fun s => s.1 ∈ tr t ∧ s.2 ∈ tr t).card =
        ∑ s ∈ W, (univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t).card := by
      simp only [card_filter]; exact sum_comm
    have h3 : ∑ s ∈ W, (univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t).card ≤ W.card * 2 := by
      refine sum_le_card_nsmul _ _ 2 fun s hs => ?_
      obtain ⟨x, -, hs⟩ := mem_biUnion.1 hs
      exact Γ.two (mem_offDiag.1 hs).2.2
    omega
  -- a line that is not usable meets `X` or has two points of one bag
  have bad : ∀ t, ¬ Usable tr X bag t → (∃ p ∈ tr t, p ∈ X) ∨
      t ∈ W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t := by
    intro t ht
    by_cases h : ∃ q ∈ tr t, q ∈ X
    · exact Or.inl h
    push Not at h
    obtain ⟨p, hp, q, hq, h1, h2⟩ : ∃ p ∈ tr t, ∃ q ∈ tr t, bag p = bag q ∧ p ≠ q := by
      by_contra hcon
      push Not at hcon
      exact ht ⟨h, hcon⟩
    exact Or.inr (mem_biUnion.2 ⟨(p, q), mem_biUnion.2 ⟨bag q, mem_univ _,
      mem_offDiag.2 ⟨mem_bp.2 ⟨h p hp, h1⟩, mem_bp.2 ⟨h q hq, rfl⟩, h2⟩⟩,
      mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩)
  have los : ∑ p ∈ Xᶜ, (m - (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card) ≤ d * m := by
    have h1 : ∀ p, m - (univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card ≤
        (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card := by
      intro p
      rw [cardU (fun t => p ∈ tr t)]
      have h2 := card_filter_add_card_filter_not (s := univ.filter fun t => p ∈ tr t) (fun t => Usable tr X bag t)
      rw [filter_filter, filter_filter, hdeg] at h2
      have h3 : (univ.filter fun t => p ∈ tr t ∧ Usable tr X bag t) =
          univ.filter fun t => Usable tr X bag t ∧ p ∈ tr t := filter_congr fun t _ => and_comm
      rw [h3] at h2
      omega
    refine (sum_le_sum fun p _ => h1 p).trans ?_
    set Y := X.biUnion fun q => univ.filter fun t => q ∈ tr t
    set Z := W.biUnion fun s => univ.filter fun t => s.1 ∈ tr t ∧ s.2 ∈ tr t
    have h2 : ∑ p ∈ Xᶜ, (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X bag t).card ≤
        ∑ t ∈ Y ∪ Z, (Xᶜ.filter fun p => p ∈ tr t).card := by
      simp only [card_filter]
      rw [sum_comm]
      rw [← sum_subset (subset_univ (Y ∪ Z))]
      · refine sum_le_sum fun t _ => sum_le_sum fun p _ => ?_
        split_ifs <;> first | omega | tauto
      · intro t _ ht
        refine sum_eq_zero fun p _ => ite_eq_right fun h => ht ?_
        rcases bad t h.2 with ⟨q, h3, h4⟩ | h3
        · exact mem_union_left _ (mem_biUnion.2 ⟨q, h4, mem_filter.2 ⟨mem_univ _, h3⟩⟩)
        · exact mem_union_right _ h3
    have h3 : ∀ t ∈ Y, (Xᶜ.filter fun p => p ∈ tr t).card ≤ 2 := by
      intro t ht
      obtain ⟨q, h3, h4⟩ := mem_biUnion.1 ht
      have h5 : (Xᶜ.filter fun p => p ∈ tr t) ⊆ (tr t).erase q := fun p hp => by
        obtain ⟨h5, h6⟩ := mem_filter.1 hp
        exact mem_erase.2 ⟨fun h => mem_compl.1 h5 (h ▸ h3), h6⟩
      refine (card_le_card h5).trans ?_
      rw [card_erase_of_mem (mem_filter.1 h4).2, Γ.card3]
    have h4 : ∀ t ∈ Z, (Xᶜ.filter fun p => p ∈ tr t).card ≤ 3 := fun t _ => by
      rw [← Γ.card3 t]; exact card_le_card fun p hp => (mem_filter.1 hp).2
    have h5 : ∑ t ∈ Y ∪ Z, (Xᶜ.filter fun p => p ∈ tr t).card ≤ Y.card * 2 + Z.card * 3 := by
      have h6 := sum_union_inter (s₁ := Y) (s₂ := Z) (f := fun t => (Xᶜ.filter fun p => p ∈ tr t).card)
      have h7 := sum_le_card_nsmul _ _ 2 h3
      have h8 := sum_le_card_nsmul _ _ 3 h4
      rw [smul_eq_mul] at h7 h8
      omega
    have h6 : Y.card ≤ X.card * m := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ m fun q _ => (hdeg q).le).trans le_rfl)
    have h7 : (2 * X.card + 12) * m ≤ d * m := Nat.mul_le_mul_right _ hX
    rw [add_mul, mul_assoc] at h7
    omega
  refine ⟨⟨fun t => Γ.card3 _, degUle, fun {p q} h => ?_⟩,
    fun t => t.2.1, fun t => t.2.2, degU, (sum_le_sum_of_subset (compl_subset_compl.2 subset_union_left)).trans los, ?_⟩
  · refine le_trans ?_ (Γ.two h)
    rw [cardU (fun t => p ∈ tr t ∧ q ∈ tr t)]
    exact card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩
  refine ⟨fun t => ?_, hm, hnm, fun x => ⟨w1 x, two x⟩, one, half, fun x => ?_, fun x => ?_, fun x y hxy => ?_,
    ?_, fun A h1 h2 => ?_⟩
  · rw [card_image_of_injOn, Γ.card3]
    exact fun p hp q hq h => t.2.2 p hp q hq h
  · rw [bdeg, ← fib, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => degUle p
  · rw [bdeg]
    refine le_trans ?_ (Nat.add_le_add_right (sum_le_sum_of_subset (s := bp (X ∪ J) bag x) fun p hp =>
      mem_bp.2 ⟨fun h => (mem_bp.1 hp).1 (mem_union_left _ h), (mem_bp.1 hp).2⟩) _)
    have h1 : ∑ p ∈ bp (X ∪ J) bag x, m ≤ ∑ p ∈ bp (X ∪ J) bag x,
        ((univ.filter fun t : {t // Usable tr X bag t} => p ∈ tr t.1).card + n) :=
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
    rw [← fib, ← fib]
    refine h1.trans ((sum_le_card_nsmul _ _ ((bp X bag y).card * 2) fun p hp => ?_).trans
      (le_of_eq (by rw [smul_eq_mul]; ring)))
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ 2 fun q hq => ?_
    exact Γ.two (fun h => hxy (by rw [← (mem_bp.1 hp).2, h, (mem_bp.1 hq).2]))
  · have h2 : (univ : Finset P) ⊆ X ∪ (univ : Finset V).biUnion (bp X bag) := by
      intro p _
      by_cases h : p ∈ X
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.2 ⟨bag p, mem_univ _, mem_bp.2 ⟨h, rfl⟩⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h6 : ((univ : Finset V).biUnion (bp X bag)).card ≤ Fintype.card V * 2 + J.card := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun x _ => fib x, sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · rw [← card_univ]
        exact sum_le_card_nsmul _ _ 2 fun x _ => two x
      · rw [← card_eq_sum_card_fiberwise (f := bag) fun _ _ => mem_coe.2 (mem_univ _)]
        exact card_le_card sdiff_subset
    rw [card_univ] at h3
    omega
  · -- the cut
    set C := A.biUnion (bp X bag)
    have hbp : ∀ A : Finset V, A.card ≤ (A.biUnion (bp X bag)).card := by
      intro A
      refine (card_le_card (t := (A.biUnion (bp X bag)).image bag) fun x hx => ?_).trans
        card_image_le
      obtain ⟨p, hp⟩ := surj x
      exact mem_image.2 ⟨p, mem_biUnion.2 ⟨x, hx, mem_bp.2 ⟨fun h => hp.1 (mem_union_left _ h), hp.2⟩⟩, hp.2⟩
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
    have h8 : (X.biUnion fun p => univ.filter fun t => p ∈ tr t).card ≤ X.card * m :=
      card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun q _ => (hdeg q).le)
    have h11 : 11532 * m ≤ m * m := Nat.mul_le_mul_right _ hm
    have h12 : X.card * m ≤ 55 * m := Nat.mul_le_mul_right _ hXm
    have h13 : Fu.card ≤ _ := le_rfl
    omega

end ReflShift.F
