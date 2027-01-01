import EvenFull.Tree

/-! The cut bound for sets with at least a fixed part of `|bc|` points. -/

namespace ReflSharp

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open HardCase.Pts (cr)
open EvenRefl (Fl nbrs_card2)
open EvenFull (geoL)
open ReflDense (toBagL GeoL numbers BagL)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable (H : Pts a b c D) (E : Fl a b c D χ r n)
include H E
variable (hD : Nat.card D = 2 * orderOf (c * b))
include hD

/-- The cut bound. -/
lemma cr_eight [Fintype G] (B : Finset (G ⧸ D)) (h1 : orderOf (c * b) ≤ 8 * B.card)
    (h2 : orderOf (c * b) ≤ 8 * Bᶜ.card) :
    orderOf (c * b) * (orderOf (c * b) * 6) ≤ 10 * cr a b D B := by
  have hd := nbrs_card2 H E hD
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have hge := fun B => H.cr_ge (A := B)
  have hni := H.cut_ninth (by omega) B
  rw [hd] at hge hni
  rw [show 3 * Nat.card D = orderOf (c * b) * 6 by omega] at hge hni
  set n := orderOf (c * b)
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 8 * B.card → 2 * B.card ≤ n + 2 →
      n * (n * 6) ≤ 10 * cr a b D B := by
    intro B h1 h2
    have h3 := hge B
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk] at h1 h2
    rw [hk, Nat.add_sub_cancel] at h3
    zify at h1 h2 h3 m0 ⊢
    have h4 : (n : ℤ) * n ≤ 10 * ((k + 1) * (n - k)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have h5 : (n * (n * 6) : ℤ) * n ≤ 10 * cr a b D B * n := by
      calc (n * (n * 6) : ℤ) * n = n * n * (n * 6) := by ring
        _ ≤ 10 * ((k + 1) * (n - k)) * (n * 6) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h5 m0
  by_cases h3 : 2 * B.card ≤ n + 2
  · exact key B h1 h3
  by_cases h4 : 2 * Bᶜ.card ≤ n + 2
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := hni (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  have h6 : 2 * n * (n * 6) = 2 * (n * (n * 6)) := by ring
  omega

/-- The cut bound. -/
lemma cr_sixteen [Fintype G] (B : Finset (G ⧸ D)) (h1 : orderOf (c * b) ≤ 16 * B.card)
    (h2 : orderOf (c * b) ≤ 16 * Bᶜ.card) :
    orderOf (c * b) * (orderOf (c * b) * 6) ≤ 18 * cr a b D B := by
  have hd := nbrs_card2 H E hD
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have hge := fun B => H.cr_ge (A := B)
  have hni := H.cut_ninth (by omega) B
  rw [hd] at hge hni
  rw [show 3 * Nat.card D = orderOf (c * b) * 6 by omega] at hge hni
  set n := orderOf (c * b)
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 16 * B.card → 2 * B.card ≤ n + 2 →
      n * (n * 6) ≤ 18 * cr a b D B := by
    intro B h1 h2
    have h3 := hge B
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk] at h1 h2
    rw [hk, Nat.add_sub_cancel] at h3
    zify at h1 h2 h3 m0 ⊢
    have h4 : (n : ℤ) * n ≤ 18 * ((k + 1) * (n - k)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have h5 : (n * (n * 6) : ℤ) * n ≤ 18 * cr a b D B * n := by
      calc (n * (n * 6) : ℤ) * n = n * n * (n * 6) := by ring
        _ ≤ 18 * ((k + 1) * (n - k)) * (n * 6) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h5 m0
  by_cases h3 : 2 * B.card ≤ n + 2
  · exact key B h1 h3
  by_cases h4 : 2 * Bᶜ.card ≤ n + 2
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := hni (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  have h6 : 2 * n * (n * 6) = 2 * (n * (n * 6)) := by ring
  omega

variable [Fintype G]

/-- The cut bound. -/
lemma cut_eight (C : Finset (G ⧸ D))
    (h1 : orderOf (c * b) ≤ 8 * C.card) (h2 : orderOf (c * b) ≤ 8 * Cᶜ.card) :
    orderOf (c * b) * orderOf (c * b) ≤ 10 * (Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card := by
  have h3 := cr_eight H E hD C h1 (h2.trans (le_of_eq (by congr!)))
  set L := Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C
  have h4 : cr a b D C ≤ L.card * 6 := by
    have h5 : cr a b D C = (Finset.univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧
        ∃ p ∈ tri a b D e, p ∉ C).card := by rw [Explode.cr_def]
    rw [h5, Finset.card_eq_sum_card_fiberwise (f := fun e => hx a b e) (t := L)]
    · refine Finset.sum_le_card_nsmul _ _ 6 fun h _ => ?_
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
      refine (Finset.card_le_card fun x hx' => ?_).trans (card_hx H e)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx').2⟩
    · intro e he
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [trh_hx H]; exact this
  have h6 : orderOf (c * b) * (orderOf (c * b) * 6) = 6 * (orderOf (c * b) * orderOf (c * b)) := by
    ring
  omega

/-- The cut bound. -/
lemma cut_sixteen (C : Finset (G ⧸ D))
    (h1 : orderOf (c * b) ≤ 16 * C.card) (h2 : orderOf (c * b) ≤ 16 * Cᶜ.card) :
    orderOf (c * b) * orderOf (c * b) ≤ 18 * (Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card := by
  have h3 := cr_sixteen H E hD C h1 (h2.trans (le_of_eq (by congr!)))
  set L := Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C
  have h4 : cr a b D C ≤ L.card * 6 := by
    have h5 : cr a b D C = (Finset.univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧
        ∃ p ∈ tri a b D e, p ∉ C).card := by rw [Explode.cr_def]
    rw [h5, Finset.card_eq_sum_card_fiberwise (f := fun e => hx a b e) (t := L)]
    · refine Finset.sum_le_card_nsmul _ _ 6 fun h _ => ?_
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
      refine (Finset.card_le_card fun x hx' => ?_).trans (card_hx H e)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx').2⟩
    · intro e he
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [trh_hx H]; exact this
  have h6 : orderOf (c * b) * (orderOf (c * b) * 6) = 6 * (orderOf (c * b) * orderOf (c * b)) := by
    ring
  omega

end

end ReflSharp
