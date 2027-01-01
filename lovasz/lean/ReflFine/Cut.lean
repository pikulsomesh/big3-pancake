import ReflMap.Inst

/-! The cut bound: sets of points whose neighbours on lines have few common neighbours. -/

namespace ReflFine

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Few pairs.** If adjacent points of `A` have at most `L` common neighbours, then `A` has at most
`|A| (|A| + L) / 4` adjacent pairs. -/
lemma few_pairs {P : Type*} (A : Finset P) (nb : P → P → Prop) (hs : ∀ p q, nb p q → nb q p) (L : ℕ)
    (h : ∀ p q, nb p q → ((A.filter (nb p)) ∩ (A.filter (nb q))).card ≤ L) :
    2 * ∑ p ∈ A, (A.filter (nb p)).card ≤ A.card * (A.card + L) := by
  set d : P → ℕ := fun p => (A.filter (nb p)).card with hd
  have h1 : ∀ p q, nb p q → d p + d q ≤ A.card + L := fun p q hpq => by
    have h2 := card_union_add_card_inter (A.filter (nb p)) (A.filter (nb q))
    have h3 := h p q hpq
    have h4 : (A.filter (nb p) ∪ A.filter (nb q)).card ≤ A.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    change (A.filter (nb p)).card + (A.filter (nb q)).card ≤ _
    omega
  have e1 : ∑ p ∈ A, ∑ q ∈ A.filter (nb p), d p = ∑ p ∈ A, d p * d p :=
    sum_congr rfl fun p _ => by rw [sum_const, smul_eq_mul]
  have e2 : ∑ p ∈ A, ∑ q ∈ A.filter (nb p), d q = ∑ p ∈ A, d p * d p := by
    rw [← e1]
    refine sum_comm' fun p q => ?_
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, hs _ _ h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, hs _ _ h.1.2⟩⟩
  have h2 : 2 * ∑ p ∈ A, d p * d p ≤ (A.card + L) * ∑ p ∈ A, d p := by
    have h3 : ∑ p ∈ A, ∑ q ∈ A.filter (nb p), (d p + d q) ≤ ∑ p ∈ A, d p * (A.card + L) :=
      sum_le_sum fun p _ => sum_le_card_nsmul _ _ _ fun q hq => h1 p q (mem_filter.1 hq).2
    have h4 : ∑ p ∈ A, ∑ q ∈ A.filter (nb p), (d p + d q) =
        ∑ p ∈ A, d p * d p + ∑ p ∈ A, d p * d p := by
      simp only [sum_add_distrib, e1, e2]
    rw [← sum_mul] at h3
    rw [mul_comm (A.card + L)]; omega
  have h3 : (∑ p ∈ A, d p) * (∑ p ∈ A, d p) ≤ A.card * ∑ p ∈ A, d p * d p := by
    have h4 : ∑ p ∈ A, ∑ q ∈ A, 2 * (d p * d q) ≤ ∑ p ∈ A, ∑ q ∈ A, (d p * d p + d q * d q) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => by
        zify; nlinarith [mul_self_nonneg ((d p : ℤ) - d q)]
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h4
    rw [← sum_mul] at h4
    omega
  change 2 * ∑ p ∈ A, d p ≤ _
  generalize ∑ p ∈ A, d p = s at *
  generalize ∑ p ∈ A, d p * d p = w at *
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · simp
  refine Nat.le_of_mul_le_mul_right ?_ h0
  have := Nat.mul_le_mul_left A.card h2
  calc 2 * s * s = 2 * (s * s) := by ring
    _ ≤ 2 * (A.card * w) := Nat.mul_le_mul_left 2 h3
    _ = A.card * (2 * w) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (E : Fl a b c D χ r n)
include H E

/-- Triples that leave a set. -/
lemma cr_few {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b)) (A : Finset (G ⧸ D)) :
    A.card * (6 * orderOf (c * b)) ≤ cr a b D A + 3 * (A.card * (A.card + L)) := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have h1 : 2 * cr a b D A + ∑ p ∈ A, ∑ q ∈ A.erase p, Pts.cod a b D p q =
      2 * (A.card * (3 * Nat.card D)) := by convert H.cr_pairs A
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, Pts.cod a b D p q ≤ ∑ p ∈ A, 12 * (A.filter (Nb a D p)).card := by
    refine sum_le_sum fun p _ => ?_
    have h3 : ∀ q ∈ A.erase p, Pts.cod a b D p q ≤ if Nb a D p q then 12 else 0 := by
      intro q hq
      have hpq := (ne_of_mem_erase hq).symm
      have h4 := H.codeg_le p q hpq
      rw [nbrs_eq H E hD, hD] at h4
      split_ifs with h
      · refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      · have h7 : Pts.cod a b D p q = (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card := by
          unfold Pts.cod; congr!
        rw [Nat.le_zero, h7, card_eq_zero, filter_eq_empty_iff]
        rintro e - ⟨h5, h6⟩
        rw [← trh_hx H] at h5 h6
        exact h (nb_of_on H hpq (mem_trh.1 h5) (mem_trh.1 h6))
    refine (sum_le_sum h3).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  rw [← mul_sum] at h2
  have h3 := few_pairs A (Nb a D) (fun p q h => nb_symm H h) L fun p q h => by
    have h4 := hL p q h
    rw [Set.ncard_eq_toFinset_card'] at h4
    refine le_trans (card_le_card fun x hx => ?_) h4
    rw [mem_inter, mem_filter, mem_filter] at hx
    rw [Set.mem_toFinset]; exact ⟨hx.1.2, hx.2.2⟩
  rw [hD] at h1
  have e1 : A.card * (3 * (2 * orderOf (c * b))) = A.card * (6 * orderOf (c * b)) := by ring
  omega

/-- Lines and triples. -/
lemma cr_le_lines (A : Finset (G ⧸ D)) : cr a b D A ≤ (univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ A) ∧ ∃ p ∈ trh a b D t, p ∉ A).card * 6 := by
  set L := univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ A) ∧ ∃ p ∈ trh a b D t, p ∉ A
  have h5 : cr a b D A = (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ A) ∧
      ∃ p ∈ tri a b D e, p ∉ A).card := by rw [Explode.cr_def]
  rw [h5, card_eq_sum_card_fiberwise (f := fun e => hx a b e) (t := L)]
  · refine sum_le_card_nsmul _ _ 6 fun h _ => ?_
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
    refine (card_le_card fun x hx' => ?_).trans (card_hx H e)
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx').2⟩
  · intro e he
    have := (mem_filter.1 (mem_coe.1 he)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [trh_hx H]; exact this

/-- **The cut bound.** -/
lemma cut_few {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b)) (k : ℕ)
    (A : Finset (G ⧸ D)) (h1 : 1 ≤ k) (hk : 3 * k + L ≤ 2 * orderOf (c * b)) (h2 : k ≤ A.card)
    (h3 : k ≤ Aᶜ.card) :
    k * (2 * orderOf (c * b)) ≤ 2 * (univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ A) ∧ ∃ p ∈ trh a b D t, p ∉ A).card + k * (k + L) := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have key : 3 * (k * (2 * k + e)) ≤ cr a b D A := by
    refine H.cut_general h1 ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · have h4 : k * (2 * k + e) ≤ k * (2 * orderOf (c * b)) := Nat.mul_le_mul_left _ (by omega)
      have h5 : k * (3 * Nat.card D) = 3 * (k * (2 * orderOf (c * b))) := by rw [hD]; ring
      omega
    · intro B b1 _ b3
      have h4 := cr_few H E hL hD B
      have h5 : B.card * (6 * orderOf (c * b)) = 3 * (B.card * (3 * k + L + e)) := by rw [← he]; ring
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le b1
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le b3
      rw [hs] at h4 h5
      have h6 : k = s + 2 + z := by omega
      have h7 : (k + s) * (3 * k + L + e) = (k + s) * (k + s + L) + k * (2 * k + e) + s * (z + 2 + e) := by
        rw [h6]; ring
      omega
  have h4 := cr_le_lines H E A
  have h5 : k * (2 * orderOf (c * b)) = k * (k + L) + k * (2 * k + e) := by rw [he]; ring
  omega

end

end ReflFine
