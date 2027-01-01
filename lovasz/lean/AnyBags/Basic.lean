import HardCase.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A set of points with triples: each point is on `m` triples, two points are on `0` or `l` common triples,
each point has `d` neighbours. How many triples leave a set. -/

namespace AnyBags

universe u

open Finset
open Classical

variable {P T : Type u} [Fintype P] [Fintype T]

/-- the triples at a point -/
noncomputable def At (tr : T → Finset P) (p : P) : Finset T := univ.filter fun t => p ∈ tr t

/-- the triples at two points -/
noncomputable def At2 (tr : T → Finset P) (p q : P) : Finset T := univ.filter fun t => p ∈ tr t ∧ q ∈ tr t

/-- the neighbours of a point -/
noncomputable def nbr (tr : T → Finset P) (p : P) : Finset P := univ.filter fun q => q ≠ p ∧ (At2 tr p q).Nonempty

/-- the triples at `p` that meet `U` -/
noncomputable def inc (tr : T → Finset P) (U : Finset P) (p : P) : ℕ := ((At tr p).filter fun t => ∃ q ∈ tr t, q ∈ U).card

/-- The triples. `conn`: two sets without a common triple are separated by at least `d` points. `cut`: at least
`2m` triples meet a set and its complement, if both have three points. -/
structure Tri (tr : T → Finset P) (l d m : ℕ) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (At tr p).card = m
  pair : ∀ p q, p ≠ q → (At2 tr p q).card = 0 ∨ (At2 tr p q).card = l
  l0 : 0 < l
  dl : l * d = 2 * m
  conn : ∀ X Z : Finset P, X.Nonempty → Z.Nonempty → (∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ∈ X → q ∉ Z) →
    d ≤ (X ∪ Z)ᶜ.card
  cut : ∀ A : Finset P, 3 ≤ A.card → 3 ≤ Aᶜ.card →
    2 * m ≤ (univ.filter fun t => (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card

variable {tr : T → Finset P} {l d m : ℕ}

lemma mem_At {p : P} {t : T} : t ∈ At tr p ↔ p ∈ tr t := by simp [At]

lemma mem_At2 {p q : P} {t : T} : t ∈ At2 tr p q ↔ p ∈ tr t ∧ q ∈ tr t := by simp [At2]

lemma mem_nbr {p q : P} : q ∈ nbr tr p ↔ q ≠ p ∧ ∃ t, p ∈ tr t ∧ q ∈ tr t := by
  simp [nbr, Finset.Nonempty, mem_At2]

lemma nbr_symm {p q : P} : q ∈ nbr tr p ↔ p ∈ nbr tr q := by
  rw [mem_nbr, mem_nbr]
  exact ⟨fun ⟨h, t, h1, h2⟩ => ⟨h.symm, t, h2, h1⟩, fun ⟨h, t, h1, h2⟩ => ⟨h.symm, t, h2, h1⟩⟩

namespace Tri
variable (H : Tri tr l d m)
include H

lemma at2 {p q : P} (h : q ∈ nbr tr p) : (At2 tr p q).card = l := by
  obtain ⟨h1, t, h2⟩ := mem_nbr.1 h
  exact (H.pair p q h1.symm).resolve_left (card_pos.2 ⟨t, mem_At2.2 h2⟩).ne'

/-- Pairs of a neighbour in `U` and a common triple. -/
lemma sum_at2 (p : P) (U : Finset P) :
    l * (nbr tr p ∩ U).card = ∑ t ∈ At tr p, (((tr t).erase p) ∩ U).card := by
  have e : ∀ t ∈ At tr p, (((tr t).erase p) ∩ U).card = ∑ q ∈ nbr tr p ∩ U, if q ∈ tr t then 1 else 0 := by
    intro t ht
    rw [← card_filter]
    refine congrArg card (Finset.ext fun q => ?_)
    simp only [mem_inter, mem_erase, mem_filter, mem_nbr]
    exact ⟨fun h => ⟨⟨⟨h.1.1, t, mem_At.1 ht, h.1.2⟩, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩⟩
  rw [sum_congr rfl e, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun q hq => ?_
  rw [← card_filter, ← H.at2 (mem_inter.1 hq).1]
  refine congrArg card (Finset.ext fun t => ?_)
  simp [mem_At2, mem_At]

lemma card_nbr (p : P) : (nbr tr p).card = d := by
  have h := H.sum_at2 p univ
  rw [inter_univ, sum_congr rfl fun t ht => (by
    rw [inter_univ, card_erase_of_mem (mem_At.1 ht), H.card3] : (((tr t).erase p) ∩ univ).card = 2),
    sum_const, H.deg, smul_eq_mul, mul_comm m, ← H.dl] at h
  exact Nat.eq_of_mul_eq_mul_left H.l0 h

lemma inc_ge (p : P) (U : Finset P) : l * (nbr tr p ∩ U).card ≤ 2 * inc tr U p := by
  rw [H.sum_at2, inc, card_filter, mul_sum]
  refine sum_le_sum fun t ht => ?_
  by_cases h : ∃ q ∈ tr t, q ∈ U
  · rw [if_pos h]
    have := card_le_card (inter_subset_left (s₁ := (tr t).erase p) (s₂ := U))
    rw [card_erase_of_mem (mem_At.1 ht), H.card3] at this; omega
  · have : (tr t).erase p ∩ U = ∅ := by
      ext q; simp only [mem_inter, mem_erase, notMem_empty, iff_false]
      exact fun h1 => h ⟨q, h1.1.2, h1.2⟩
    simp [this]

lemma inc_ge' {p : P} {U : Finset P} (h : (nbr tr p ∩ U).Nonempty) : l ≤ inc tr U p := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨h1, h2⟩ := mem_inter.1 hq
  rw [← H.at2 h1]
  refine card_le_card fun t ht => ?_
  obtain ⟨h3, h4⟩ := mem_At2.1 ht
  exact mem_filter.2 ⟨mem_At.2 h3, q, h4, h2⟩

lemma nbr_out {p : P} {X W : Finset P} (hp : p ∈ X) :
    d + 1 ≤ (nbr tr p ∩ (X ∪ W)ᶜ).card + X.card + W.card := by
  have h1 : (nbr tr p).card ≤ (nbr tr p ∩ (X ∪ W)ᶜ).card + ((X.erase p) ∪ W).card := by
    rw [← card_inter_add_card_sdiff (nbr tr p) (X ∪ W)ᶜ]
    refine Nat.add_le_add_left (card_le_card fun q hq => ?_) _
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
    have h3 := (mem_nbr.1 h1).1
    simp only [mem_compl, mem_union, not_not, mem_erase] at h2 ⊢
    tauto
  have h2 := card_union_le (X.erase p) W
  have h3 := card_pos.2 ⟨p, hp⟩
  rw [H.card_nbr] at h1
  rw [card_erase_of_mem hp] at h2
  omega

lemma inc_one {p : P} {X W : Finset P} (hp : p ∈ X) :
    l * (d + 1) ≤ 2 * inc tr (X ∪ W)ᶜ p + l * (X.card + W.card) := by
  have h1 := H.inc_ge p (X ∪ W)ᶜ
  have h2 := Nat.mul_le_mul_left l (H.nbr_out (W := W) hp)
  rw [add_assoc, mul_add l (nbr tr p ∩ (X ∪ W)ᶜ).card] at h2
  exact h2.trans (Nat.add_le_add_right h1 _)

lemma ends (X U : Finset P) : ∑ x ∈ X, (nbr tr x ∩ U).card = ∑ u ∈ U, (nbr tr u ∩ X).card := by
  have e : ∀ (A B : Finset P), ∑ x ∈ A, (nbr tr x ∩ B).card = ∑ x ∈ A, ∑ u ∈ B, if u ∈ nbr tr x then 1 else 0 := by
    intro A B
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter]; refine congrArg card (Finset.ext fun u => ?_)
    simp [and_comm]
  rw [e, e, sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp only [nbr_symm (p := x)]

/-- **Triples that leave `X` and `W`**, counted at the points of `X`. -/
lemma inc_sum {X W : Finset P} (hXW : Disjoint X W) (h1 : 2 ≤ X.card) (h2 : 2 ≤ (X ∪ W)ᶜ.card) :
    l * d ≤ ∑ x ∈ X, inc tr (X ∪ W)ᶜ x + l * (W.card + 1) := by
  set U := (X ∪ W)ᶜ with hU
  have hsum : l * ∑ x ∈ X, (nbr tr x ∩ U).card ≤ 2 * ∑ x ∈ X, inc tr U x := by
    rw [mul_sum, mul_sum]; exact sum_le_sum fun x _ => H.inc_ge x U
  have fin : ∀ s j : ℕ, 2 ≤ s → d + 1 = j + 2 + s + W.card → s * (j + 2) ≤ ∑ x ∈ X, (nbr tr x ∩ U).card →
      l * d ≤ ∑ x ∈ X, inc tr U x + l * (W.card + 1) := by
    intro s j hs hd h
    obtain rfl : d = s + j + (W.card + 1) := by omega
    have h3 : 2 * (s + j) ≤ s * (j + 2) := by nlinarith
    have h4 := Nat.mul_le_mul_left l (h3.trans h)
    have h5 : l * (2 * (s + j)) = 2 * (l * (s + j)) := by ring
    rw [mul_add]; omega
  by_cases c1 : X.card + W.card + 1 ≤ d
  · refine fin X.card (d - (X.card + W.card + 1)) h1 (by omega) ?_
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    have := H.nbr_out (W := W) hx
    rw [← hU] at this; omega
  by_cases c2 : U.card + W.card + 1 ≤ d
  · refine fin U.card (d - (U.card + W.card + 1)) h2 (by omega) ?_
    rw [H.ends, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u hu => ?_
    have h3 := H.nbr_out (W := W) hu
    have h4 : (U ∪ W)ᶜ = X := by
      ext q
      have : q ∈ X → q ∉ W := fun h1 => disjoint_left.1 hXW h1
      simp only [hU, mem_compl, mem_union]; tauto
    rw [h4] at h3; omega
  set D := X.filter fun x => (nbr tr x ∩ U).Nonempty with hD
  have h3 : d ≤ D.card + W.card := by
    by_cases h : (X \ D).Nonempty
    · refine (H.conn (X \ D) U h (card_pos.1 (by omega)) ?_).trans ?_
      · intro t p hp q hq h3 h4
        obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
        refine h6 (mem_filter.2 ⟨h5, q, mem_inter.2 ⟨mem_nbr.2 ⟨?_, t, hp, hq⟩, h4⟩⟩)
        rintro rfl
        rw [hU, mem_compl, mem_union] at h4; exact h4 (Or.inl h5)
      · refine le_trans (card_le_card fun q hq => ?_) (card_union_le D W)
        rw [hU] at hq
        simp only [mem_compl, mem_union, mem_sdiff] at hq ⊢
        tauto
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      have := card_le_card h; omega
  have h4 : l * D.card ≤ ∑ x ∈ X, inc tr U x := by
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (card_nsmul_le_sum D _ _ fun x hx => H.inc_ge' (mem_filter.1 hx).2) ?_
    exact sum_le_sum_of_subset (filter_subset _ _)
  have h5 := Nat.mul_le_mul_left l h3
  rw [mul_add] at h5 ⊢; omega

end Tri

end AnyBags
