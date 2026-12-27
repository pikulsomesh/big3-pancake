import FaceOverlap.Group

/-! Many triples cross between two sets of points outside a small set `Z`: the first part of Lemma 6 of
`lovasz/FACE_OVERLAP.md`. -/

namespace FaceOverlap

universe u

open Finset HardCase
open FaceAny (Arc)
open FaceSmall (unit unit_mul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {Z : Finset (G ⧸ D)} [Fintype G]
  (H : Pts a b c D)
include H

omit H in
lemma meets_ntr (A B : Finset (G ⧸ D)) : meets a b D A B =
    ∑ g : G, if 0 < ntr a b D A g ∧ 0 < ntr a b D B g then 1 else 0 := by
  rw [meets, card_filter]
  refine sum_congr rfl fun g _ => ?_
  simp only [← ntr_pos]

omit H in
lemma meets_comm (A B : Finset (G ⧸ D)) : meets a b D A B = meets a b D B A := by
  rw [meets_ntr, meets_ntr]; exact sum_congr rfl fun g _ => by simp only [and_comm]

omit H in
lemma meets_mono {A A' B B' : Finset (G ⧸ D)} (h : A ⊆ A') (h' : B ⊆ B') :
    meets a b D A B ≤ meets a b D A' B' :=
  card_le_card fun g hg => by
    obtain ⟨-, ⟨p, h1, h2⟩, q, h3, h4⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨mem_univ _, ⟨p, h1, h h2⟩, q, h3, h' h4⟩

/-- Every triple that meets two disjoint sets contains at most two pairs between them. -/
lemma arcs_le {A B : Finset (G ⧸ D)} (h : Disjoint A B) :
    unit a D * ∑ x ∈ A, (B.filter fun y => Arc a D x y).card ≤ 2 * meets a b D A B := by
  have h1 : unit a D * ∑ x ∈ A, (B.filter fun y => Arc a D x y).card =
      ∑ x ∈ A, ∑ y ∈ B, (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_congr rfl fun y hy => cod_arc H x y fun e => disjoint_left.1 h hx (e ▸ hy), ← sum_filter,
      sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ x ∈ A, ∑ y ∈ B, (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card =
      ∑ g : G, ntr a b D A g * ntr a b D B g := by
    simp only [card_filter]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    have e : ∀ A : Finset (G ⧸ D), ntr a b D A g = ∑ x ∈ A, if x ∈ tri a b D g then 1 else 0 := fun A => by
      rw [← card_filter, ntr]; congr 1; ext x; simp [and_comm]
    rw [e, e, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : x ∈ tri a b D g <;> by_cases h2 : y ∈ tri a b D g <;> simp [h1, h2]
  rw [h1, h2, meets_ntr, mul_sum]
  refine sum_le_sum fun g _ => ?_
  have h3 : ntr a b D A g + ntr a b D B g ≤ 3 := by
    rw [← H.tri_card g, ntr, ntr, ← card_union_of_disjoint]
    · exact card_le_card fun x hx => by
        rcases mem_union.1 hx with h | h <;> exact (mem_filter.1 h).1
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 h (mem_filter.1 hx).2 (mem_filter.1 hx').2
  generalize ntr a b D A g = i at *
  generalize ntr a b D B g = j at *
  have : i ≤ 3 := by omega
  have : j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> simp at *

omit [Fintype G] H in
lemma arc_irr (H : Pts a b c D) (x : G ⧸ D) : ¬ Arc a D x x := by
  rintro ⟨g, h1, h2⟩; exact H.ne1 g (h1.trans h2.symm)

/-- neighbours of a point of `X` outside `X` and `Z` -/
lemma out_ge (X : Finset (G ⧸ D)) {x : G ⧸ D} (hx : x ∈ X) :
    (nbrs a D).ncard + 1 ≤ ((X ∪ Z)ᶜ.filter fun y => Arc a D x y).card + X.card + Z.card := by
  have h1 : univ.filter (fun y => Arc a D x y) ⊆ ((X ∪ Z)ᶜ.filter fun y => Arc a D x y) ∪ (X.erase x ∪ Z) := by
    intro y hy
    have hy := (mem_filter.1 hy).2
    have hne : y ≠ x := fun e => arc_irr H x (e ▸ hy)
    simp only [mem_union, mem_filter, mem_compl, mem_erase]
    tauto
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_union_le (X.erase x) Z
  have h4 : (univ.filter fun y => Arc a D x y).card = (nbrs a D).ncard := by
    rw [← FaceAny.arc_out (a := a) x]
  rw [card_erase_of_mem hx] at h3
  have := card_pos.2 ⟨x, hx⟩
  omega

/-- **Lemma 6, one group.** If `9|Z| + 40 ≤ 4d`, at least `1.1 d` units of triples cross between two sets
of at least four points that together are all points outside `Z`. -/
lemma ample (hd : 40 ≤ (nbrs a D).ncard) (hl : 9 * Z.card + 40 ≤ 4 * (nbrs a D).ncard) {X : Finset (G ⧸ D)}
    (hX : Disjoint X Z) (h1 : 4 ≤ X.card) (h2 : 4 ≤ (X ∪ Z)ᶜ.card) :
    11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D X (X ∪ Z)ᶜ := by
  -- a set with fewer than `d/3` points
  have small : ∀ X : Finset (G ⧸ D), 4 ≤ X.card → 3 * X.card < (nbrs a D).ncard →
      11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D X (X ∪ Z)ᶜ := by
    intro X h1 h2
    have h3 := arcs_le H (A := X) (B := (X ∪ Z)ᶜ) (disjoint_left.2 fun x hx h' =>
      mem_compl.1 h' (mem_union_left _ hx))
    have h4 := card_nsmul_le_sum X (fun x => ((X ∪ Z)ᶜ.filter fun y => Arc a D x y).card)
      ((nbrs a D).ncard + 1 - X.card - Z.card) fun x hx => by have := out_ge H (Z := Z) X hx; omega
    rw [smul_eq_mul] at h4
    have h5 := Nat.mul_le_mul_left (unit a D) h4
    have h6 : 11 * (nbrs a D).ncard ≤ 5 * (X.card * ((nbrs a D).ncard + 1 - X.card - Z.card)) := by
      obtain ⟨r, hr⟩ : ∃ r, (nbrs a D).ncard + 1 = X.card + Z.card + r := ⟨(nbrs a D).ncard + 1 - X.card - Z.card, by omega⟩
      rw [show (nbrs a D).ncard + 1 - X.card - Z.card = r by omega]
      generalize (nbrs a D).ncard = d at *
      generalize X.card = x at *
      generalize Z.card = l at *
      zify at *
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]
    have h7 := Nat.mul_le_mul_left (unit a D) h6
    nlinarith
  have hcompl : (X ∪ Z)ᶜ ∪ Z = Xᶜ := by
    ext x
    have := fun h : x ∈ X => disjoint_left.1 hX h
    simp only [mem_union, mem_compl]; tauto
  rcases lt_or_ge (3 * X.card) (nbrs a D).ncard with h | h
  · exact small X h1 h
  rcases lt_or_ge (3 * (X ∪ Z)ᶜ.card) (nbrs a D).ncard with h' | h'
  · have := small _ h2 h'
    rwa [hcompl, compl_compl, meets_comm] at this
  have l1 := cr_large H hd X h (h'.trans (Nat.mul_le_mul_left 3 (card_le_card
    (compl_subset_compl.2 subset_union_left))))
  have l2 := cr_large H hd (X ∪ Z)ᶜ h' (h.trans (Nat.mul_le_mul_left 3 (card_le_card
    (by rw [compl_compl]; exact subset_union_left))))
  have l3 : Pts.cr a b D X + Pts.cr a b D (X ∪ Z)ᶜ ≤ 2 * meets a b D X (X ∪ Z)ᶜ + Z.card * (3 * Nat.card D) := by
    rw [cr_ntr, cr_ntr, meets_ntr, ← ntr_sum H, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have h1 := ntr_split H hX g
    have h2 := ntr_compl H X g
    have h3 := ntr_compl H (X ∪ Z)ᶜ g
    split_ifs <;> omega
  have hu := unit_mul (a := a) (D := D)
  have h8 := Nat.mul_le_mul_right ((nbrs a D).ncard * unit a D) hl
  generalize Pts.cr a b D X = c1 at *
  generalize Pts.cr a b D (X ∪ Z)ᶜ = c2 at *
  generalize meets a b D X (X ∪ Z)ᶜ = f at *
  have h9 : 2 * (Z.card * (3 * Nat.card D)) = Z.card * ((nbrs a D).ncard * unit a D) := by rw [← hu]; ring
  generalize Z.card * (3 * Nat.card D) = e at *
  generalize (nbrs a D).ncard = d at *
  generalize unit a D = w at *
  nlinarith

end FaceOverlap
