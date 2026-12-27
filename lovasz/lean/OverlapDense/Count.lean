import ManyNeighbours.Lines

/-! Counting in a system of lines without triangles: a set of fewer than `2m - 2` points misses a
line. -/

namespace OverlapDense

open Finset ManyNeighbours
open Classical

universe u

variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}

/-- The points on the lines through the points of `t₀`. -/
lemma card_ge (Γ : Geo tr m) (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (t₀ : T) :
    6 * m ≤ Fintype.card P + 6 := by
  let A : P → Finset P := fun p =>
    ((univ.filter fun t => p ∈ tr t).erase t₀).biUnion fun t => (tr t).erase p
  have mA : ∀ {p r}, r ∈ A p ↔ ∃ t, t ≠ t₀ ∧ p ∈ tr t ∧ r ≠ p ∧ r ∈ tr t := by
    intro p r
    simp only [A, mem_biUnion, mem_erase, mem_filter, mem_univ, true_and]
    tauto
  have cA : ∀ p ∈ tr t₀, (A p).card = 2 * (m - 1) := by
    intro p hp
    rw [card_biUnion]
    · have h : ((univ.filter fun t => p ∈ tr t).erase t₀).card = m - 1 := by
        have h0 : t₀ ∈ univ.filter fun t => p ∈ tr t := mem_filter.2 ⟨mem_univ _, hp⟩
        rw [card_erase_of_mem h0, hdeg]
      rw [sum_congr rfl fun t ht => (card_erase_of_mem
        (mem_filter.1 (mem_of_mem_erase ht)).2).trans (by rw [Γ.card3 t]), sum_const, h,
        smul_eq_mul, mul_comm]
    · intro t ht t' ht' hne
      refine disjoint_left.2 fun r h1 h2 => hne ?_
      obtain ⟨h3, h4⟩ := mem_erase.1 h1
      exact Γ.two h3 h4 (mem_filter.1 (mem_of_mem_erase ht)).2 (mem_erase.1 h2).2
        (mem_filter.1 (mem_of_mem_erase ht')).2
  have h1 : ((tr t₀).biUnion A).card = 6 * (m - 1) := by
    rw [card_biUnion, sum_congr rfl cA, sum_const, Γ.card3, smul_eq_mul]
    · ring
    · intro p hp q hq hpq
      refine disjoint_left.2 fun r h1 h2 => ?_
      obtain ⟨t, a1, a2, a3, a4⟩ := mA.1 h1
      obtain ⟨t', b1, b2, b3, b4⟩ := mA.1 h2
      exact a1 (Γ.tri a3 hpq b3.symm a4 a2 hp hq b2 b4)
  have h2 := card_le_univ ((tr t₀).biUnion A)
  omega

/-- A small set of points misses a line. -/
lemma exists_line (Γ : Geo tr m) (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (t₀ : T)
    (X : Finset P) (hX : 3 * X.card + 6 < 6 * m) : ∃ t, ∀ p ∈ tr t, p ∉ X := by
  by_contra hcon
  push Not at hcon
  have h1 : Fintype.card P * m = Fintype.card T * 3 := by
    have h : ∑ p : P, (univ.filter fun t => p ∈ tr t).card = ∑ t : T, (tr t).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => by simp
    rw [sum_congr rfl fun p _ => hdeg p, sum_congr rfl fun t _ => Γ.card3 t] at h
    simpa using h
  have h2 : Fintype.card T ≤ X.card * m := by
    have h3 : (univ : Finset T) ⊆ X.biUnion fun p => univ.filter fun t => p ∈ tr t := by
      intro t _
      obtain ⟨p, hp, hpX⟩ := hcon t
      exact mem_biUnion.2 ⟨p, hpX, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    exact (card_le_card h3).trans (card_biUnion_le_card_mul _ _ _ fun p _ => (hdeg p).le)
  have h4 := card_ge Γ hdeg t₀
  have h5 : Fintype.card P ≤ 3 * X.card := by
    refine Nat.le_of_mul_le_mul_right (c := m) ?_ (by omega)
    rw [h1, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_left 3 h2
  omega

end OverlapDense
