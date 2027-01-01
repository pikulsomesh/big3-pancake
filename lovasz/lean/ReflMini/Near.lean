import ReflMini.Sys

/-! Neighbours in a set of points: sums over the points of a set. -/

namespace ReflMini

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

/-- The points of `X` on a line with `p`. -/
noncomputable def nX (tr : T → Finset P) (X : Finset P) (p : P) : Finset P :=
  X.filter fun x => ∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p

lemma mem_nX {X : Finset P} {p x : P} : x ∈ nX tr X p ↔ x ∈ X ∧ ∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p := by
  simp [nX]

lemma nX_card_le (X : Finset P) (p : P) : (nX tr X p).card ≤ X.card := card_le_card (filter_subset _ _)

lemma nX_card_lt {X : Finset P} {p : P} (h : p ∈ X) : (nX tr X p).card + 1 ≤ X.card := by
  have : nX tr X p ⊆ X.erase p := fun x hx => by
    obtain ⟨h1, t, -, -, h2⟩ := mem_nX.1 hx
    exact mem_erase.2 ⟨h2, h1⟩
  have h1 := card_le_card this
  have h2 := card_erase_add_one h
  omega

lemma nX_union (X Y : Finset P) (p : P) : (nX tr (X ∪ Y) p).card ≤ (nX tr X p).card + (nX tr Y p).card := by
  rw [nX, filter_union]; exact card_union_le _ _

lemma nX_disj {X Y : Finset P} (h : Disjoint X Y) (p : P) :
    (nX tr (X ∪ Y) p).card = (nX tr X p).card + (nX tr Y p).card := by
  rw [nX, filter_union, card_union_of_disjoint]; · rfl
  exact disjoint_filter_filter h

/-- Double counting. -/
lemma nX_swap (S X : Finset P) : ∑ p ∈ S, (nX tr X p).card = ∑ u ∈ X, (nX tr S u).card := by
  simp only [nX, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun p _ => ?_
  congr 1
  refine propext ⟨?_, ?_⟩ <;> rintro ⟨t, h1, h2, h3⟩ <;> exact ⟨t, h2, h1, h3.symm⟩

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W)
include H

lemma nX_two {p q : P} {t : T} (hp : p ∈ tr t) (hq : q ∈ tr t) (hne : p ≠ q) (X : Finset P) :
    (nX tr X p).card + (nX tr X q).card ≤ X.card + L := by
  have h1 := card_union_add_card_inter (nX tr X p) (nX tr X q)
  have h2 : (nX tr X p ∪ nX tr X q).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h3 : (nX tr X p ∩ nX tr X q).card ≤ L := by
    refine (card_le_card fun x hx => ?_).trans (H.co p q t hp hq hne X)
    obtain ⟨h4, h5⟩ := mem_inter.1 hx
    exact mem_filter.2 ⟨(mem_filter.1 h4).1, (mem_filter.1 h4).2, (mem_filter.1 h5).2⟩
  omega

/-- Two points on a line that have a common neighbour off `X`. -/
lemma nX_two' {p q u : P} {t t₁ t₂ : T} (hp : p ∈ tr t) (hq : q ∈ tr t) (hne : p ≠ q) {X : Finset P} (hu : u ∉ X)
    (a1 : p ∈ tr t₁) (a2 : u ∈ tr t₁) (a3 : u ≠ p) (b1 : q ∈ tr t₂) (b2 : u ∈ tr t₂) (b3 : u ≠ q) :
    (nX tr X p).card + (nX tr X q).card + 1 ≤ X.card + L := by
  have h := nX_two H hp hq hne (insert u X)
  have key : ∀ p, (∃ t, p ∈ tr t ∧ u ∈ tr t ∧ u ≠ p) → (nX tr (insert u X) p).card = (nX tr X p).card + 1 := by
    intro p hp
    rw [nX, filter_insert, if_pos hp, card_insert_of_notMem fun h => hu (mem_filter.1 h).1]
    rfl
  rw [key p ⟨t₁, a1, a2, a3⟩, key q ⟨t₂, b1, b2, b3⟩, card_insert_of_notMem hu] at h
  omega

/-- **The sum of the degrees in a set.** -/
lemma nX_sum (S : Finset P) : 2 * ∑ p ∈ S, (nX tr S p).card ≤ S.card * (S.card + L) := by
  set d : P → ℕ := fun p => (nX tr S p).card with hd
  have h1 : ∑ p ∈ S, ∑ q ∈ nX tr S p, (d p + d q) ≤ (∑ p ∈ S, d p) * (S.card + L) := by
    rw [sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    obtain ⟨-, t, h1, h2, h3⟩ := mem_nX.1 hq
    exact nX_two H h1 h2 h3.symm S
  have h2 : ∑ p ∈ S, ∑ q ∈ nX tr S p, d q = ∑ p ∈ S, d p * d p := by
    have e : ∀ p ∈ S, ∑ q ∈ nX tr S p, d q = ∑ q ∈ S, if (∃ t, p ∈ tr t ∧ q ∈ tr t ∧ q ≠ p) then d q else 0 :=
      fun p _ => by rw [nX, sum_filter]
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    congr 1
    rw [hd]
    simp only [nX]
    congr 1; ext x
    simp only [mem_filter, and_congr_right_iff]
    intro _
    refine ⟨?_, ?_⟩ <;> rintro ⟨t, h1, h2, h3⟩ <;> exact ⟨t, h2, h1, h3.symm⟩
  have h3 : ∑ p ∈ S, ∑ q ∈ nX tr S p, d p = ∑ p ∈ S, d p * d p :=
    sum_congr rfl fun p _ => by rw [sum_const, smul_eq_mul]
  simp only [sum_add_distrib] at h1
  rw [h2, h3] at h1
  have h4 : (∑ p ∈ S, d p) ^ 2 ≤ S.card * ∑ p ∈ S, d p ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) d
    simpa using this
  simp only [pow_two] at h4
  set D := ∑ p ∈ S, d p
  set E := ∑ p ∈ S, d p * d p
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · rw [h0]; simp
  refine Nat.le_of_mul_le_mul_left (c := D) ?_ h0
  have h5 := Nat.mul_le_mul_left S.card h1
  nlinarith

/-- The neighbours of the points of `C`. -/
lemma nX_C (S : Finset P) : ∑ u ∈ C, (nX tr S u).card ≤ 2 * (S.card + L) := by
  have h1 : P₁ ∈ C.erase P₀ := mem_erase.2 ⟨H.h01.symm, H.h1⟩
  have c1 := card_erase_add_one H.h0
  have c2 := card_erase_add_one h1
  have hc := H.C4
  rw [← add_sum_erase _ _ H.h0, ← add_sum_erase _ _ h1]
  have hE : ∀ x ∈ (C.erase P₀).erase P₁, (nX tr S P₀).card + (nX tr S x).card ≤ S.card + L ∧
      (nX tr S P₁).card + (nX tr S x).card ≤ S.card + L := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_erase.1 hx
    obtain ⟨h3, h4⟩ := mem_erase.1 h3
    obtain ⟨⟨t, a1, a2⟩, t', b1, b2⟩ := H.cn x h4 h3 h2
    exact ⟨nX_two H a1 a2 h3.symm S, nX_two H b1 b2 h2.symm S⟩
  have k0 := nX_card_le (tr := tr) S P₀
  have k1 := nX_card_le (tr := tr) S P₁
  obtain ⟨t, t0, t1⟩ := H.adj
  have k2 := nX_two H t0 t1 H.h01 S
  rcases (by omega : ((C.erase P₀).erase P₁).card = 0 ∨ ((C.erase P₀).erase P₁).card = 1 ∨
    ((C.erase P₀).erase P₁).card = 2) with h | h | h
  · rw [card_eq_zero.1 h, sum_empty]; omega
  · obtain ⟨x, hx⟩ := card_eq_one.1 h
    rw [hx, sum_singleton]
    have := hE x (by rw [hx]; simp)
    omega
  · obtain ⟨x, y, hne, hx⟩ := card_eq_two.1 h
    rw [hx, sum_pair hne]
    have := hE x (by rw [hx]; simp)
    have := hE y (by rw [hx]; simp)
    omega

/-- The neighbours of the points of another bag. -/
lemma nX_bag {v : V} (h : kd tr bag L M₀ M₁ P₀ v ≠ 0) (S : Finset P) :
    ∑ u ∈ fb bag v, (nX tr S u).card ≤ S.card + L := by
  have two : ∀ x x', x ≠ x' → x ∈ M₀ ∪ M₁ → x ∉ M₀ ∩ M₁ → fb bag v = {x, x'} →
      ∑ u ∈ fb bag v, (nX tr S u).card ≤ S.card + L := by
    intro x x' hne h1 h2 e
    obtain ⟨t, ht⟩ := card_pos.1 (show 0 < mates tr bag x by have := H.mt x h1 h2; omega)
    obtain ⟨t1, q, t2, t3, t4⟩ := mem_filter.1 ht
    have hx : x ∈ fb bag v := by rw [e]; simp
    have hq : q ∈ fb bag v := mem_fb.2 (t4.trans (mem_fb.1 hx))
    rw [e, mem_insert, mem_singleton] at hq
    obtain rfl := hq.resolve_left t3
    rw [e, sum_pair hne]
    exact nX_two H (mem_At.1 t1) t2 t3.symm S
  rcases H.kind v with ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩ | ⟨e, h'⟩
  · exact absurd e h
  · obtain ⟨y, x, x', y0, y1, -⟩ := h'
    have : 0 < (M₀ ∩ M₁).card := card_pos.2 ⟨y, mem_inter.2 ⟨y0, y1⟩⟩
    have := H.cJ; have := H.ok.nums
    omega
  · obtain ⟨x, x', hne, a1, a2, b1, b2, e, -⟩ := h'
    exact two x x' hne (mem_union_left _ a1) (fun h => a2 (mem_inter.1 h).2) e
  · obtain ⟨x, x', hne, a1, a2, b1, b2, e, -⟩ := h'
    exact two x x' hne (mem_union_right _ a1) (fun h => a2 (mem_inter.1 h).1) e
  · obtain ⟨x, -, -, e⟩ := h'
    rw [e, sum_singleton]
    have := nX_card_le (tr := tr) S x
    omega

end

end ReflMini
