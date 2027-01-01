import ReflBlow.TwContra

/-! No normal partition if the points in pairs are fewer than `0.9 m`: a line in huge parts has two points
there, and some point is on almost `m` such lines. -/

namespace ReflBlow.Odd.Tw

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_bp)
open OddSharp (GeoL nbr mem_nbr nbr_symm inc_le few_large)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n d e : ℕ}

/-- **There is no normal partition**, if few points are in pairs. -/
theorem contra_short (B : BagL tr X bag m n d e) (N : Normal fun t => (tr t).image bag) {Np Nq : Finset P}
    (sup : ∀ p, p ∉ X → p ∉ Np → p ∉ Nq → wt' X bag (bag p) = 1)
    (hc : 100 * (Np.card + Nq.card) ≤ 90 * m) (hdn : 70 * (d + 140) ≤ m) : False := by
  have hm6 := B.H.hm
  have m0 : 0 < m := by omega
  have mm0 : 0 < m * m := Nat.mul_pos m0 m0
  have aA0 : (hA N X m).card ≤ Np.card + Nq.card +
      ((hA N X m).filter fun p => wt' X bag (bag p) = 1).card := by
    have h : hA N X m ⊆ (Np ∪ Nq) ∪ (hA N X m).filter fun p => wt' X bag (bag p) = 1 := by
      intro p hp
      by_cases h1 : p ∈ Np
      · exact mem_union_left _ (mem_union_left _ h1)
      by_cases h2 : p ∈ Nq
      · exact mem_union_left _ (mem_union_right _ h2)
      exact mem_union_right _ (mem_filter.2 ⟨hp, sup p (mem_filter.1 hp).2.1 h1 h2⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  obtain ⟨n1, n2, n3⟩ := numbers B N (by omega)
  have hGF : (hG N (wt' X bag) m).card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  have hdm : 70 * ((d + 140) * m) ≤ m * m := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hdn
  have n1' : 46 * (m * m) ≤ 100 * (m * (hA N X m).card) := by
    have := Nat.mul_le_mul_left m n1; linarith
  have aA' := Nat.mul_le_mul_left m aA0
  rw [mul_add] at aA'
  have hc' : 100 * (m * (Np.card + Nq.card)) ≤ 90 * (m * m) := by
    have := Nat.mul_le_mul_left m hc; linarith
  obtain ⟨d', -⟩ : ∃ d' : P, d' ∈ hA N X m := card_pos.1 (by omega)
  set A := hA N X m with hAdef
  set sA := (A.filter fun p => wt' X bag (bag p) = 1).card with hsA
  set M := hG N (wt' X bag) m with hM
  set z := zz X bag N d' with hz
  have hzt : ∀ t ∈ M, z t ∈ tr t ∧ z t ∉ A := fun t ht => zz_spec B N d' t ht
  have hzS : ∀ t ∈ M, z t ∈ zS N X bag := fun t ht => zz_mem B N d' t ht
  let gg : P → ℕ := fun y => gz M z y
  have sG : M.card = ∑ y ∈ zS N X bag, gg y := card_eq_sum_card_fiberwise hzS
  have ggb : ∀ y ∈ zS N X bag, m ≤ gg y + nz' N m y + (m - (univ.filter fun t => y ∈ tr t).card) :=
    fun y hy => gz_big B N d' hy
  have sN := sum_nz' B N
  have cZ : m * (zS N X bag).card ≤ M.card + (hN N m).card + (d + 140) * m := by
    have h1 : (zS N X bag).card * m ≤ M.card + (hN N m).card +
        ∑ y ∈ zS N X bag, (m - (univ.filter fun t => y ∈ tr t).card) := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ ggb).trans ?_
      rw [sum_add_distrib, sum_add_distrib, ← sG]
      omega
    have h2 : ∑ y ∈ zS N X bag, (m - (univ.filter fun t => y ∈ tr t).card) ≤ d * m :=
      (sum_le_sum_of_subset fun y hy => mem_compl.2 (mem_filter.1 hy).2.1).trans B.los
    have h3 : d * m ≤ (d + 140) * m := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm m]
    omega
  -- each line at `y` has two points in huge parts
  have inA : ∀ y, gg y ≤ A.card := by
    intro y
    have pair : ∀ t ∈ M, ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ A ∧ R ∈ A ∧ S ≠ R := fun t ht => good_pair B N ht
    have h1 : (M.filter fun t => z t = y).card * 2 ≤
        ∑ S ∈ A ∩ nbr tr y, ((M.filter fun t => z t = y).filter fun t => S ∈ tr t).card := by
      simp only [card_filter _ (M.filter fun t => z t = y)]
      rw [sum_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨S, hS, R, hR, aS, aR, hne⟩ := pair t h1
      rw [← card_filter, ← card_pair hne]
      have key : ∀ x ∈ tr t, x ∈ A → x ∈ A ∩ nbr tr y := fun x hx aX =>
        mem_inter.2 ⟨aX, mem_nbr.2 ⟨fun h => (hzt t h1).2 (by rw [h2, ← h]; exact aX), t,
          h2 ▸ (hzt t h1).1, hx⟩⟩
      refine card_le_card fun x hx => ?_
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_filter.2 ⟨key _ hS aS, hS⟩, mem_filter.2 ⟨key _ hR aR, hR⟩]
    have h2 : ∀ S ∈ A ∩ nbr tr y, ((M.filter fun t => z t = y).filter fun t => S ∈ tr t).card ≤ 2 := by
      intro S hS
      have h3 := (mem_nbr.1 (mem_inter.1 hS).2).1
      refine (card_le_card fun t ht => ?_).trans (B.Γ.two h3)
      obtain ⟨h4, h5⟩ := mem_filter.1 ht
      obtain ⟨h6, h7⟩ := mem_filter.1 h4
      exact mem_filter.2 ⟨mem_univ _, h5, h7 ▸ (hzt t h6).1⟩
    have h3 := h1.trans (sum_le_card_nsmul _ _ 2 h2)
    have h4 : (A ∩ nbr tr y).card ≤ A.card := card_le_card inter_subset_left
    rw [smul_eq_mul] at h3
    change (M.filter fun t => z t = y).card ≤ _
    omega
  have up : M.card ≤ (zS N X bag).card * A.card := by
    rw [sG, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun y _ => inA y
  -- `A` is large
  have a1 : ∀ k : ℕ, k * (m * (zS N X bag).card) < 1000 * M.card → k * (m * m) ≤ 1000 * (m * A.card) := by
    intro k hk
    have h : k * m ≤ 1000 * A.card := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left (zS N X bag).card h.le
      have h1 : 1000 * M.card ≤ k * (m * (zS N X bag).card) := by
        calc 1000 * M.card ≤ 1000 * ((zS N X bag).card * A.card) := Nat.mul_le_mul_left _ up
          _ = (zS N X bag).card * (1000 * A.card) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      omega
    have := Nat.mul_le_mul_left m h
    linarith
  have a2 := a1 860 (by omega)
  have a3 := a1 930 (by omega)
  omega

end ReflBlow.Odd.Tw
