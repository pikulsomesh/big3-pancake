import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Graphs in which adjacent vertices have few common neighbours have few edges. -/

namespace EvenEight

open Finset
open Classical

variable {X : Type*} {r : X → X → Prop}

/-- the degree of `p` inside `A` -/
noncomputable def dg (r : X → X → Prop) (A : Finset X) (p : X) : ℕ := (A.filter fun q => r p q).card

/-- twice the number of edges inside `A` -/
noncomputable def ed (r : X → X → Prop) (A : Finset X) : ℕ := ∑ p ∈ A, dg r A p

lemma ed_even (hs : ∀ p q, r p q → r q p) (hi : ∀ p, ¬ r p p) (A : Finset X) : Even (ed r A) := by
  let K : SimpleGraph A := ⟨fun p q => r p q, ⟨fun p q h => hs _ _ h⟩, ⟨fun p h => hi _ h⟩⟩
  have h := K.sum_degrees_eq_twice_card_edges
  refine ⟨K.edgeFinset.card, ?_⟩
  rw [← two_mul, ← h, ed, ← sum_coe_sort A]
  refine sum_congr rfl fun p _ => ?_
  rw [dg, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_bij (fun (q : A) _ => (q : X)) (fun q hq => ?_) (fun _ _ _ _ h => Subtype.ext h)
    fun q hq => ?_).symm
  · rw [SimpleGraph.mem_neighborFinset] at hq
    exact mem_filter.2 ⟨q.2, hq⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    exact ⟨⟨q, h1⟩, by rw [SimpleGraph.mem_neighborFinset]; exact h2, rfl⟩

/-- Counting over the edges. -/
lemma sq_le (hs : ∀ p q, r p q → r q p) (A : Finset X) (j : ℕ)
    (hj : ∀ p ∈ A, ∀ q ∈ A, r p q → (A.filter fun s => r p s ∧ r q s).card ≤ j) :
    2 * ∑ p ∈ A, dg r A p * dg r A p ≤ ed r A * (A.card + j) := by
  have h1 : ∑ p ∈ A, ∑ q ∈ A.filter (fun q => r p q), (dg r A p + dg r A q) =
      2 * ∑ p ∈ A, dg r A p * dg r A p := by
    have e1 : ∑ p ∈ A, ∑ q ∈ A.filter (fun q => r p q), dg r A p = ∑ p ∈ A, dg r A p * dg r A p :=
      sum_congr rfl fun p _ => by rw [sum_const, smul_eq_mul]; rfl
    have e2 : ∑ p ∈ A, ∑ q ∈ A.filter (fun q => r p q), dg r A q = ∑ p ∈ A, dg r A p * dg r A p := by
      rw [← e1]
      refine sum_comm' fun p q => ?_
      simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1, hs _ _ h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, hs _ _ h.1.2⟩⟩
    simp only [sum_add_distrib]
    rw [e1, e2, two_mul]
  rw [← h1, ed, sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [dg, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq, hpq⟩ := mem_filter.1 hq
  have h2 := card_union_add_card_inter (A.filter fun s => r p s) (A.filter fun s => r q s)
  have h3 : ((A.filter fun s => r p s) ∪ A.filter fun s => r q s).card ≤ A.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h4 := hj p hp q hq hpq
  rw [← filter_and] at h2
  unfold dg
  omega

/-- The bounds for the number of edges. -/
lemma ed_le (hs : ∀ p q, r p q → r q p) (A : Finset X) (j k : ℕ)
    (hj : ∀ p ∈ A, ∀ q ∈ A, r p q → (A.filter fun s => r p s ∧ r q s).card ≤ j) :
    2 * ((2 * k + 1) * ed r A) ≤ ed r A * (A.card + j) + 2 * (A.card * (k * (k + 1))) := by
  have h1 := sq_le hs A j hj
  have h2 : (2 * k + 1) * ed r A ≤ ∑ p ∈ A, dg r A p * dg r A p + A.card * (k * (k + 1)) := by
    rw [ed, mul_sum, ← smul_eq_mul (A.card), ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    generalize dg r A p = d
    rcases le_total d k with h | h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rcases i with _ | i <;> nlinarith
  omega

/-- At most two common neighbours. -/
lemma ed_two (hs : ∀ p q, r p q → r q p) (hi : ∀ p, ¬ r p p) (A : Finset X)
    (hj : ∀ p ∈ A, ∀ q ∈ A, r p q → (A.filter fun s => r p s ∧ r q s).card ≤ 2) :
    (A.card = 4 → ed r A ≤ 12) ∧ (A.card = 5 → ed r A ≤ 16) ∧ (A.card = 6 → ed r A ≤ 24) ∧
    (A.card = 7 → ed r A ≤ 32) ∧ (A.card = 8 → ed r A ≤ 40) := by
  obtain ⟨e, he⟩ := ed_even hs hi A
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ed_le hs A 2 2 hj; rw [h] at this; omega
  · have := ed_le hs A 2 3 hj; rw [h] at this; omega
  · have := ed_le hs A 2 4 hj; rw [h] at this; omega
  · have := ed_le hs A 2 4 hj; rw [h] at this; omega
  · have := ed_le hs A 2 5 hj; rw [h] at this; omega

/-- At most one common neighbour. -/
lemma ed_one (hs : ∀ p q, r p q → r q p) (hi : ∀ p, ¬ r p p) (A : Finset X)
    (hj : ∀ p ∈ A, ∀ q ∈ A, r p q → (A.filter fun s => r p s ∧ r q s).card ≤ 1) :
    (A.card = 4 → ed r A ≤ 8) ∧ (A.card = 5 → ed r A ≤ 14) := by
  obtain ⟨e, he⟩ := ed_even hs hi A
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ed_le hs A 1 2 hj; rw [h] at this; omega
  · have := ed_le hs A 1 3 hj; rw [h] at this; omega

end EvenEight
