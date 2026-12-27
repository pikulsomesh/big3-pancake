import LargeOdd.TwoSets
import LargeOdd.Balls

/-! Sets of points with few leaving edges, and Theorem G of `lovasz/large_odd/LARGE_ODD.md` for a set `Z`
of points that a group `E` permutes. -/

namespace LargeOdd

universe u

open Finset HardCase FaceAny PathTheorem
open Tiling (esc)
open Face (nZ)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {m ν : ℕ}

/-! ### Edges to points outside `Z` -/

section
variable [Fintype G]

/-- the number of edges from `A` to points outside `A` and `Z` -/
noncomputable def fi (a : G) (D : Subgroup G) (Z A : Finset (G ⧸ D)) : ℕ := out a D A (A ∪ Z)ᶜ

lemma out_symm (ha : a * a = 1) (A B : Finset (G ⧸ D)) : out a D A B = out a D B A := by
  refine card_bij (fun g _ => g * a) (fun g hg => ?_) (fun _ _ _ _ h => mul_right_cancel h) fun g hg => ?_
  · have := (mem_filter.1 hg).2
    exact mem_filter.2 ⟨mem_univ _, this.2, by rw [mul_assoc, ha, mul_one]; exact this.1⟩
  · have := (mem_filter.1 hg).2
    exact ⟨g * a, mem_filter.2 ⟨mem_univ _, this.2, by rw [mul_assoc, ha, mul_one]; exact this.1⟩, by
      rw [mul_assoc, ha, mul_one]⟩

lemma esc_split {Z A : Finset (G ⧸ D)} (hA : Disjoint A Z) : esc D A a = fi a D Z A + out a D A Z := by
  rw [esc_eq, fi, out, out, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  have h1 : ((g * a : G) : G ⧸ D) ∈ A → ((g * a : G) : G ⧸ D) ∉ Z := fun h => disjoint_left.1 hA h
  simp only [mem_compl, mem_union]
  by_cases x : (g : G ⧸ D) ∈ A <;> by_cases y : ((g * a : G) : G ⧸ D) ∈ A <;>
    by_cases z : ((g * a : G) : G ⧸ D) ∈ Z <;> simp_all

lemma fi_union (Z A B : Finset (G ⧸ D)) (hA : Disjoint A Z) (hB : Disjoint B Z) :
    fi a D Z (A ∩ B) + fi a D Z (A ∪ B) ≤ fi a D Z A + fi a D Z B := by
  simp only [fi, out, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  simp only [mem_compl, mem_union, mem_inter]
  by_cases x : (g : G ⧸ D) ∈ A <;> by_cases x' : (g : G ⧸ D) ∈ B <;>
    by_cases y : ((g * a : G) : G ⧸ D) ∈ A <;> by_cases y' : ((g * a : G) : G ⧸ D) ∈ B <;>
    by_cases z : ((g * a : G) : G ⧸ D) ∈ Z <;> simp [x, x', y, y', z]

lemma fi_compl (ha : a * a = 1) {Z A : Finset (G ⧸ D)} (hA : Disjoint A Z) :
    fi a D Z (Zᶜ \ A) = fi a D Z A := by
  have e1 : (Zᶜ \ A ∪ Z)ᶜ = A := by
    ext x
    have := @disjoint_left _ A Z
    simp only [mem_compl, mem_union, mem_sdiff, not_or, not_and, not_not]
    exact ⟨fun h => h.1 h.2, fun h => ⟨fun _ => h, disjoint_left.1 hA h⟩⟩
  have e2 : (A ∪ Z)ᶜ = Zᶜ \ A := by
    ext x; simp only [mem_compl, mem_union, mem_sdiff, not_or]; tauto
  rw [fi, e1, fi, e2, out_symm ha]

lemma fi_sdiff (ha : a * a = 1) (Z A B : Finset (G ⧸ D)) (hA : Disjoint A Z) (hB : Disjoint B Z) :
    fi a D Z (A \ B) + fi a D Z (B \ A) ≤ fi a D Z A + fi a D Z B := by
  have hB' : Disjoint (Zᶜ \ B) Z := disjoint_left.2 fun x hx hz => mem_compl.1 (mem_sdiff.1 hx).1 hz
  have h := fi_union (a := a) Z A (Zᶜ \ B) hA hB'
  have e1 : A ∩ (Zᶜ \ B) = A \ B := by
    ext x
    simp only [mem_inter, mem_sdiff, mem_compl]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, disjoint_left.1 hA h.1, h.2⟩⟩
  have e2 : A ∪ (Zᶜ \ B) = Zᶜ \ (B \ A) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_compl, not_and, not_not]
    constructor
    · rintro (h | h)
      · exact ⟨disjoint_left.1 hA h, fun _ => h⟩
      · exact ⟨h.1, fun h' => absurd h' h.2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ∈ B
      · exact Or.inl (h2 hx)
      · exact Or.inr ⟨h1, hx⟩
  rwa [e1, e2, fi_compl ha (hB.mono_left sdiff_subset), fi_compl ha hB] at h

/-! ### Translates -/

/-- the translate `eA` -/
noncomputable def tr (e : G) (A : Finset (G ⧸ D)) : Finset (G ⧸ D) := univ.filter fun p => e⁻¹ • p ∈ A

lemma mem_tr {e : G} {A : Finset (G ⧸ D)} {p : G ⧸ D} : p ∈ tr e A ↔ e⁻¹ • p ∈ A := by simp [tr]

lemma card_tr (e : G) (A : Finset (G ⧸ D)) : (tr e A).card = A.card :=
  card_bij (fun p _ => e⁻¹ • p) (fun p hp => mem_tr.1 hp) (fun _ _ _ _ h => smul_left_cancel _ h) fun p hp =>
    ⟨e • p, mem_tr.2 (by rwa [inv_smul_smul]), inv_smul_smul _ _⟩

lemma out_tr (e : G) (A B : Finset (G ⧸ D)) : out a D (tr e A) (tr e B) = out a D A B := by
  refine card_bij (fun g _ => e⁻¹ * g) (fun g hg => ?_) (fun _ _ _ _ h => mul_left_cancel h) fun g hg => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨mem_univ _, mem_tr.1 h1, by rw [mul_assoc]; exact mem_tr.1 h2⟩
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    refine ⟨e * g, mem_filter.2 ⟨mem_univ _, mem_tr.2 ?_, mem_tr.2 ?_⟩, by group⟩
    · change ((e⁻¹ * (e * g) : G) : G ⧸ D) ∈ A
      rwa [inv_mul_cancel_left]
    · change ((e⁻¹ * (e * g * a) : G) : G ⧸ D) ∈ B
      rwa [mul_assoc, inv_mul_cancel_left]

lemma tr_inv {E : Subgroup G} {Z : Finset (G ⧸ D)} (hE : ∀ e ∈ E, ∀ p ∈ Z, e • p ∈ Z) {e : G} (he : e ∈ E) :
    tr e Z = Z := by
  ext p
  rw [mem_tr]
  exact ⟨fun h => by have := hE e he _ h; rwa [smul_inv_smul] at this, fun h => hE _ (E.inv_mem he) _ h⟩

lemma tr_disj {E : Subgroup G} {Z A : Finset (G ⧸ D)} (hE : ∀ e ∈ E, ∀ p ∈ Z, e • p ∈ Z) {e : G} (he : e ∈ E)
    (hA : Disjoint A Z) : Disjoint (tr e A) Z :=
  disjoint_left.2 fun _ hp hz => disjoint_left.1 hA (mem_tr.1 hp) (hE _ (E.inv_mem he) _ hz)

lemma fi_tr {E : Subgroup G} {Z : Finset (G ⧸ D)} (hE : ∀ e ∈ E, ∀ p ∈ Z, e • p ∈ Z) {e : G} (he : e ∈ E)
    (A : Finset (G ⧸ D)) : fi a D Z (tr e A) = fi a D Z A := by
  have : (tr e A ∪ Z)ᶜ = tr e (A ∪ Z)ᶜ := by
    conv_lhs => rw [← tr_inv hE he]
    ext p; simp only [mem_compl, mem_union, mem_tr]
  rw [fi, this, out_tr, fi]

/-- A set with fewest leaving edges among the sets that are not too small and not too large, and the smallest
such set. -/
lemma exists_min (ha : a * a = 1) {Z A : Finset (G ⧸ D)} (hA : Disjoint A Z) (h1 : m ≤ 2 * A.card)
    (h2 : m ≤ 2 * (Zᶜ \ A).card) : ∃ B, Disjoint B Z ∧ m ≤ 2 * B.card ∧ B.card ≤ (Zᶜ \ B).card ∧
      fi a D Z B ≤ fi a D Z A ∧ ∀ C, Disjoint C Z → m ≤ 2 * C.card → m ≤ 2 * (Zᶜ \ C).card →
        fi a D Z B ≤ fi a D Z C ∧ (fi a D Z C ≤ fi a D Z B → B.card ≤ C.card) := by
  let F : Finset (Finset (G ⧸ D)) := univ.filter fun C => Disjoint C Z ∧ m ≤ 2 * C.card ∧ m ≤ 2 * (Zᶜ \ C).card
  have mF : ∀ {C}, C ∈ F ↔ Disjoint C Z ∧ m ≤ 2 * C.card ∧ m ≤ 2 * (Zᶜ \ C).card := by
    intro C; simp only [F, mem_filter, mem_univ, true_and]
  obtain ⟨B₀, hB₀, m0⟩ := exists_min_image F (fi a D Z) ⟨A, mF.2 ⟨hA, h1, h2⟩⟩
  obtain ⟨B, hB, m1⟩ := exists_min_image (F.filter fun C => fi a D Z C ≤ fi a D Z B₀) card
    ⟨B₀, mem_filter.2 ⟨hB₀, le_rfl⟩⟩
  obtain ⟨hB, hB'⟩ := mem_filter.1 hB
  obtain ⟨b1, b2, b3⟩ := mF.1 hB
  refine ⟨B, b1, b2, ?_, hB'.trans (m0 A (mF.2 ⟨hA, h1, h2⟩)), fun C c1 c2 c3 => ?_⟩
  · have e : Zᶜ \ (Zᶜ \ B) = B := by
      ext x
      simp only [mem_sdiff, mem_compl, not_and, not_not]
      exact ⟨fun h => h.2 h.1, fun h => ⟨disjoint_left.1 b1 h, fun _ => h⟩⟩
    refine m1 _ (mem_filter.2 ⟨mF.2 ⟨?_, b3, by rw [e]; exact b2⟩, by rw [fi_compl ha b1]; exact hB'⟩)
    exact disjoint_left.2 fun x hx hz => mem_compl.1 (mem_sdiff.1 hx).1 hz
  · have hC : C ∈ F := mF.2 ⟨c1, c2, c3⟩
    exact ⟨hB'.trans (m0 C hC), fun h => m1 C (mem_filter.2 ⟨hC, h.trans hB'⟩)⟩

/-- Step 3: the translates of the minimal set are equal or disjoint. -/
lemma translate (ha : a * a = 1) {E : Subgroup G} {Z B : Finset (G ⧸ D)} (hE : ∀ e ∈ E, ∀ p ∈ Z, e • p ∈ Z)
    (hB : Disjoint B Z) (h1 : m ≤ B.card) (h2 : B.card ≤ (Zᶜ \ B).card)
    (hmin : ∀ C, Disjoint C Z → m ≤ 2 * C.card → m ≤ 2 * (Zᶜ \ C).card →
        fi a D Z B ≤ fi a D Z C ∧ (fi a D Z C ≤ fi a D Z B → B.card ≤ C.card))
    {e : G} (he : e ∈ E) {p : G ⧸ D} (hp : p ∈ B) (hp' : p ∈ tr e B) : tr e B = B := by
  set B' := tr e B with hBd
  have c' : B'.card = B.card := card_tr e B
  have f' : fi a D Z B' = fi a D Z B := fi_tr hE he B
  have d' : Disjoint B' Z := tr_disj hE he hB
  have i1 := card_inter_add_card_sdiff B B'
  have i2 := card_inter_add_card_sdiff B' B
  rw [inter_comm] at i2
  have u1 := card_union_add_card_inter B B'
  have hU : ∀ C : Finset (G ⧸ D), Disjoint C Z → (Zᶜ \ C).card + C.card = Zᶜ.card := fun C hC =>
    card_sdiff_add_card_eq_card fun x hx => mem_compl.2 (disjoint_left.1 hC hx)
  have dd1 : Disjoint (B ∩ B') Z := hB.mono_left inter_subset_left
  have dd2 : Disjoint (B ∪ B') Z := disjoint_union_left.2 ⟨hB, d'⟩
  have dd3 : Disjoint (B \ B') Z := hB.mono_left sdiff_subset
  have dd4 : Disjoint (B' \ B) Z := d'.mono_left sdiff_subset
  have v0 := hU B hB
  have v1 := hU _ dd1
  have v2 := hU _ dd2
  have v3 := hU _ dd3
  have v4 := hU _ dd4
  have hpos : 0 < (B ∩ B').card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
  by_contra hne
  have hlt : (B ∩ B').card < B.card := by
    refine lt_of_le_of_ne (card_le_card inter_subset_left) fun h => hne ?_
    have h3 : B ∩ B' = B := eq_of_subset_of_card_le inter_subset_left h.ge
    exact (eq_of_subset_of_card_le (inter_eq_left.1 h3) c'.le).symm
  rcases (by omega : m ≤ 2 * (B ∩ B').card ∨ m ≤ 2 * (B \ B').card) with h | h
  · have m1 := hmin _ dd1 h (by omega)
    have m2 := hmin _ dd2 (by omega) (by omega)
    have m3 := fi_union (a := a) Z B B' hB d'
    have := m1.2 (by omega)
    omega
  · have m1 := hmin _ dd3 h (by omega)
    have m2 := hmin _ dd4 (by omega) (by omega)
    have m3 := fi_sdiff ha Z B B' hB d'
    have := m1.2 (by omega)
    omega

/-- the edges from the points of `Z` to other points, if every point of `Z` has two neighbours in `Z` -/
lemma out_compl_le {Z : Finset (G ⧸ D)} (hD : Nat.card D = 2 * m)
    (h2 : ∀ p ∈ Z, 2 ≤ (Z.filter fun q => Arc a D p q).card) : out a D Z Zᶜ ≤ Z.card * (2 * m - 2) := by
  rw [out, card_eq_sum_card_fiberwise (f := fun g : G => (g : G ⧸ D)) (t := Z)
    (fun g hg => (mem_filter.1 (mem_coe.1 hg)).2.1), ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  have h3 : (univ.filter fun g : G => (g : G ⧸ D) = p).card = 2 * m := by
    have := Pts.card_fibre (D := D) (1 : G) p
    rw [← hD]; simpa only [mul_one] using this
  have h4 : (Z.filter fun q => Arc a D p q).card ≤
      (univ.filter fun g : G => (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) ∈ Z).card := by
    refine card_le_card_of_surjOn (fun g : G => ((g * a : G) : G ⧸ D)) fun q hq => ?_
    obtain ⟨hq, g, h1, h2⟩ := mem_filter.1 (mem_coe.1 hq)
    exact ⟨g, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1, by rw [h2]; exact hq⟩), h2⟩
  have h5 : ((univ.filter fun g : G => (g : G ⧸ D) ∈ Z ∧ ((g * a : G) : G ⧸ D) ∈ Zᶜ).filter fun g : G => (g : G ⧸ D) = p).card +
      (univ.filter fun g : G => (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) ∈ Z).card ≤
      (univ.filter fun g : G => (g : G ⧸ D) = p).card := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun g h h' => by
      simp only [mem_filter, mem_compl] at h h'
      exact h.1.2.2 h'.2.2)]
    refine card_le_card fun g hg => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at hg ⊢
    exact hg.elim (fun h => h.2) fun h => h.1
  have := h2 p hp
  omega

/-- Step 4: few edges go from the minimal set to `Z`. -/
lemma out_le (ha : a * a = 1) {E : Subgroup G} {Z B : Finset (G ⧸ D)} (hE : ∀ e ∈ E, ∀ p ∈ Z, e • p ∈ Z)
    (hEc : Nat.card E = Z.card) (hD : Nat.card D = 2 * m)
    (h2 : ∀ p ∈ Z, 2 ≤ (Z.filter fun q => Arc a D p q).card)
    (hB : Disjoint B Z) (hf : 0 < fi a D Z B)
    (ht : ∀ e ∈ E, ∀ p, p ∈ B → p ∈ tr e B → tr e B = B) :
    out a D B Z ≤ fi a D Z B * (2 * m - 2) := by
  obtain ⟨g₀, hg0⟩ := card_pos.1 hf
  obtain ⟨-, g1, g2⟩ := mem_filter.1 hg0
  -- a point is in at most `fi B` translates
  have key : ∀ p : G ⧸ D, (univ.filter fun e => e ∈ E ∧ p ∈ tr e B).card ≤ fi a D Z B := by
    intro p
    rcases (univ.filter fun e => e ∈ E ∧ p ∈ tr e B).eq_empty_or_nonempty with h | ⟨e₀, h0⟩
    · rw [h]; exact Nat.zero_le _
    obtain ⟨-, e1, e2⟩ := mem_filter.1 h0
    refine card_le_card_of_injOn (fun e => e⁻¹ * e₀ * g₀) (fun e he => ?_) fun x _ y _ h => ?_
    · obtain ⟨-, x1, x2⟩ := mem_filter.1 he
      have hx : e⁻¹ * e₀ ∈ E := E.mul_mem (E.inv_mem x1) e1
      have h3 : tr (e⁻¹ * e₀) B = B := ht _ hx (e⁻¹ • p) (mem_tr.1 x2) (mem_tr.2 (by
        rw [smul_smul]
        have : (e⁻¹ * e₀)⁻¹ * e⁻¹ = e₀⁻¹ := by group
        rw [this]; exact mem_tr.1 e2))
      have h4 : ∀ q : G ⧸ D, (e⁻¹ * e₀) • q ∈ B ↔ q ∈ B := fun q => by
        conv_lhs => rw [← h3, mem_tr, inv_smul_smul]
      have h5 : ∀ q : G ⧸ D, (e⁻¹ * e₀) • q ∈ Z → q ∈ Z := fun q hq => by
        have := hE _ (E.inv_mem hx) _ hq; rwa [inv_smul_smul] at this
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h4 _).2 g1, ?_⟩)
      rw [mem_compl, mem_union, not_or] at g2 ⊢
      have ea : e⁻¹ * e₀ * g₀ * a = e⁻¹ * e₀ * (g₀ * a) := mul_assoc _ _ _
      change ((e⁻¹ * e₀ * g₀ * a : G) : G ⧸ D) ∉ B ∧ ((e⁻¹ * e₀ * g₀ * a : G) : G ⧸ D) ∉ Z
      rw [ea]
      exact ⟨fun h => g2.1 ((h4 _).1 h), fun h => g2.2 (h5 _ h)⟩
    · exact inv_injective (mul_right_cancel (mul_right_cancel h))
  have hZ0 : 0 < Z.card := hEc ▸ Nat.card_pos
  -- count all translates
  have h3 : Nat.card E * out a D B Z ≤ out a D Zᶜ Z * fi a D Z B := by
    have h4 : ∑ e ∈ univ.filter (fun e => e ∈ E), out a D (tr e B) Z = Nat.card E * out a D B Z := by
      rw [sum_congr rfl fun e he => ?_, sum_const, smul_eq_mul]
      · congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      · have he := (mem_filter.1 he).2
        conv_lhs => rw [← tr_inv hE he]
        exact out_tr e B Z
    rw [← h4]
    simp only [out, card_filter]
    rw [sum_comm, sum_mul]
    refine sum_le_sum fun g _ => ?_
    by_cases hg : ((g * a : G) : G ⧸ D) ∈ Z
    · simp only [hg, and_true, mem_compl]
      by_cases hz : (g : G ⧸ D) ∈ Z
      · rw [sum_eq_zero fun e he => ite_eq_right fun h =>
          disjoint_left.1 (tr_disj hE (mem_filter.1 he).2 hB) h hz]
        exact Nat.zero_le _
      · rw [ite_eq_left hz, one_mul, ← card_filter, filter_filter]
        exact key _
    · simp [hg]
  rw [out_symm ha Zᶜ Z, hEc] at h3
  have h5 := Nat.mul_le_mul_right (fi a D Z B) (out_compl_le (a := a) hD h2)
  refine Nat.le_of_mul_le_mul_left ?_ hZ0
  calc _ ≤ _ := h3
    _ ≤ _ := h5
    _ = _ := by ring
end

section
variable [Fintype G] (H : Free2 a b c D m)
include H

lemma eU_fi {Z A : Finset (G ⧸ D)} (hA : Disjoint A Z) : eU (tri a b D) (1 / 6 : ℚ) Z A = fi a D Z A := by
  have h : ∀ g, np (tri a b D) A g * (3 - np (tri a b D) A g - nZ (tri a b D) Z g) =
      np (tri a b D) A g * np (tri a b D) (A ∪ Z)ᶜ g := by
    intro g
    have h1 := np_add (τ := tri a b D) hA g
    have h2 := np_add (τ := tri a b D) (disjoint_compl_right (a := A ∪ Z)) g
    rw [union_compl, np, filter_true_of_mem fun x _ => mem_univ x, H.tri_card, h1, np_Z (τ := tri a b D) (Z := Z)] at h2
    congr 1; omega
  rw [eU, μ, sum_congr rfl fun g _ => h g, cross₂ H (disjoint_compl_right.mono_left subset_union_left), fi]
  push_cast; ring

omit H in
lemma card_pts' (A : Finset (G ⧸ D)) : (univ.filter fun g : G => (g : G ⧸ D) ∈ A).card = Nat.card D * A.card := by
  convert Tiling.card_pts A

/-- Isoperimetry for sets of at most half of a ball. -/
lemma iso_ball (hm : 0 < m) {A : Finset (G ⧸ D)} {R : ℕ}
    (hA : 2 * A.card ≤ (ball a D ((1 : G) : G ⧸ D) R).card) : m * A.card ≤ R * esc D A a := by
  have hb := ball_pos H.toPts R
  set β := (ball a D ((1 : G) : G ⧸ D) R).card with hβ
  let S : Finset G := univ.filter fun h => (h : G ⧸ D) ∈ ball a D ((1 : G) : G ⧸ D) R
  have hS : S.card = 2 * m * β := by rw [← H.cardD]; exact card_pts' (ball a D ((1 : G) : G ⧸ D) R)
  have h1 : ∑ h ∈ S, esc D A h ≤ S.card * (R * esc D A a) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun h hh => ?_
    obtain ⟨w, hw⟩ := (connected H.toPts).exists_walk_length_eq_dist ((1 : G) : G ⧸ D) (h : G ⧸ D)
    have h2 := esc_walk H.a2 A w 1 h rfl rfl
    have h3 := (mem_filter.1 (mem_filter.1 hh).2).2
    rw [inv_one, one_mul, hw] at h2
    exact h2.trans (Nat.mul_le_mul_right _ h3)
  have h2 : (2 * m * A.card) * (2 * m * (β - A.card)) ≤ ∑ h ∈ S, esc D A h := by
    simp only [esc_eq]
    rw [sum_comm, ← H.cardD, ← card_pts' A, card_filter, sum_mul]
    refine sum_le_sum fun g _ => ?_
    by_cases hg : (g : G ⧸ D) ∈ A
    · simp only [hg, true_and, ite_true, one_mul]
      rw [← card_filter]
      have h3 : (S.filter fun h => ((g * h : G) : G ⧸ D) ∈ A).card ≤ Nat.card D * A.card := by
        rw [← card_pts' A]
        exact card_le_card_of_injOn (fun h => g * h) (fun h hh => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
          (mem_filter.1 (mem_coe.1 hh)).2⟩)) fun _ _ _ _ h => mul_left_cancel h
      have h4 := card_filter_add_card_filter_not (s := S) (fun h => ((g * h : G) : G ⧸ D) ∈ A)
      rw [hS, ← H.cardD] at h4
      rw [Nat.mul_sub]
      omega
    · simp [hg]
  rw [hS] at h1
  have h3 := h2.trans h1
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * m * β)
  calc 2 * m * β * (m * A.card) ≤ 2 * m * (2 * (β - A.card)) * (m * A.card) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = (2 * m * A.card) * (2 * m * (β - A.card)) := by ring
    _ ≤ _ := h3
end

/-- Step 6: balls grow at least linearly. -/
lemma ball_growth [Fintype G] (H : Pts a b c D) {r R : ℕ} (hr : 1 ≤ r) (hrR : r < R)
    (hR : ∃ p, R ≤ (pointGraph a D).dist ((1 : G) : G ⧸ D) p) :
    (ball a D ((1 : G) : G ⧸ D) r).card * R ≤ (2 * r + 1) * (ball a D ((1 : G) : G ⧸ D) (R - 1)).card := by
  have con := connected H
  rcases Nat.lt_or_ge (2 * r + 1) R with h | h
  swap
  · have h1 : (ball a D ((1 : G) : G ⧸ D) r).card ≤ (ball a D ((1 : G) : G ⧸ D) (R - 1)).card :=
      card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.trans (by omega)⟩
    calc _ ≤ (ball a D ((1 : G) : G ⧸ D) (R - 1)).card * (2 * r + 1) := Nat.mul_le_mul h1 h
      _ = _ := mul_comm _ _
  obtain ⟨p, hp⟩ := hR
  obtain ⟨f, f0, hf⟩ := path H ((1 : G) : G ⧸ D) p
  have hd : (pointGraph a D).dist ((1 : G) : G ⧸ D) (f R) = R := by
    have := hf 0 R (Nat.zero_le _) hp
    rwa [f0, Nat.sub_zero] at this
  set N := R / (2 * r + 1) with hN
  have hNR : N * (2 * r + 1) ≤ R := Nat.div_mul_le_self _ _
  have h1 := pack H ((1 : G) : G ⧸ D) (f R) r (f := f) (S := ball a D (f (N * (2 * r + 1) / 2)) (R - 1))
    (fun i j hij hj => hf i j hij (by omega)) (fun i hi q hq => by
      rw [hd] at hi
      have h2 := (mem_filter.1 hq).2
      have h3 : i * (2 * r + 1) ≤ N * (2 * r + 1) := Nat.mul_le_mul_right _ hi
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h4 := con.dist_triangle (u := f (N * (2 * r + 1) / 2)) (v := f (i * (2 * r + 1))) (w := q)
      rcases le_total (i * (2 * r + 1)) (N * (2 * r + 1) / 2) with h5 | h5
      · have h6 := hf _ _ h5 (by omega)
        rw [SimpleGraph.dist_comm] at h6
        omega
      · have h6 := hf _ _ h5 (by omega)
        omega)
  rw [hd] at h1
  rw [card_ball H (f _)] at h1
  have h2 := Nat.lt_div_mul_add (a := R) (b := 2 * r + 1) (by omega)
  rw [← hN] at h1 h2
  calc _ ≤ (ball a D ((1 : G) : G ⧸ D) r).card * ((2 * r + 1) * (N + 1)) :=
        Nat.mul_le_mul_left _ (by rw [mul_add, mul_one, mul_comm]; omega)
    _ = (2 * r + 1) * ((N + 1) * (ball a D ((1 : G) : G ⧸ D) r).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- The end of the proof: a set `B` of at most half of the points with few edges to points outside `Z` and
not too many to `Z` is impossible if balls grow. -/
lemma no_set [Fintype G] (H : Free2 a b c D m) {Z B : Finset (G ⧸ D)} {r : ℕ} (hr : 2 ≤ r) (hm : 15 ≤ m)
    (hmr : 15 * r ≤ 2 * m) (hν : 2 * r * ν ≤ m) (dB : Disjoint B Z) (hvB : 2 * B.card ≤ Nat.card (G ⧸ D))
    (b3 : fi a D Z B ≤ 5 * m + 2) (hBs : 27 * m + 20 < 20 * B.card)
    (hout : out a D B Z ≤ fi a D Z B * (2 * m - 2)) (hout' : out a D B Z ≤ B.card * ν)
    (hb : 20 * (2 * r + 1) * m ≤ (ball a D ((1 : G) : G ⧸ D) r).card ∨
      ∀ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p ≤ r) : False := by
  have hesc := esc_split (a := a) dB
  -- the first case
  have case1 : 2 * B.card ≤ (ball a D ((1 : G) : G ⧸ D) r).card → False := by
    intro h
    have h3 := iso_ball H (by omega) h
    rw [hesc] at h3
    have h4 : 2 * (r * out a D B Z) ≤ m * B.card :=
      calc _ ≤ 2 * (r * (B.card * ν)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hout')
        _ = 2 * r * ν * B.card := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hν
    have h5 : r * fi a D Z B ≤ r * (5 * m + 2) := Nat.mul_le_mul_left _ b3
    have h6 : 15 * r * (5 * m + 2) ≤ 2 * m * (5 * m + 2) := Nat.mul_le_mul_right _ hmr
    have h7 : m * (15 * B.card) ≤ m * (4 * (5 * m + 2)) := by
      rw [mul_add] at h3
      have h8 : m * B.card ≤ 2 * (r * (5 * m + 2)) := by omega
      calc m * (15 * B.card) = 15 * (m * B.card) := by ring
        _ ≤ 15 * (2 * (r * (5 * m + 2))) := Nat.mul_le_mul_left _ h8
        _ = 2 * (15 * r * (5 * m + 2)) := by ring
        _ ≤ 2 * (2 * m * (5 * m + 2)) := Nat.mul_le_mul_left _ h6
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_left h7 (by omega)
    omega
  rcases hb with hb | hb
  swap
  · refine case1 (hvB.trans (le_of_eq ?_))
    rw [ball, filter_true_of_mem fun p _ => hb p, card_univ, Nat.card_eq_fintype_card]
  by_cases hBr : 2 * B.card ≤ (ball a D ((1 : G) : G ⧸ D) r).card
  · exact case1 hBr
  -- the second case: the least ball with `2|B|` points
  have hex : ∃ R, 2 * B.card ≤ (ball a D ((1 : G) : G ⧸ D) R).card := by
    refine ⟨univ.sup fun p => (pointGraph a D).dist ((1 : G) : G ⧸ D) p, hvB.trans (le_of_eq ?_)⟩
    rw [ball, filter_true_of_mem fun p _ => le_sup (f := fun p => (pointGraph a D).dist ((1 : G) : G ⧸ D) p) (mem_univ p),
      card_univ, Nat.card_eq_fintype_card]
  set R := Nat.find hex with hRd
  have hR := Nat.find_spec hex
  have hRr : r < R := by
    by_contra h
    push Not at h
    exact hBr (hR.trans (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.trans h⟩))
  have hR1 := Nat.find_min hex (show R - 1 < R by omega)
  have hfar : ∃ p, R ≤ (pointGraph a D).dist ((1 : G) : G ⧸ D) p := by
    by_contra h
    push Not at h
    refine hR1 (hvB.trans (le_of_eq ?_))
    rw [ball, filter_true_of_mem fun p _ => by have := h p; omega, card_univ, Nat.card_eq_fintype_card]
  have h3 := ball_growth H.toPts (by omega) hRr hfar
  have h4 := iso_ball H (by omega) hR
  set β := (ball a D ((1 : G) : G ⧸ D) r).card
  set β' := (ball a D ((1 : G) : G ⧸ D) (R - 1)).card
  have h5 : esc D B a ≤ (5 * m + 2) * (2 * m - 1) := by
    calc _ ≤ fi a D Z B * (2 * m - 1) := by
          rw [hesc, show 2 * m - 1 = (2 * m - 2) + 1 by omega, mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ b3
  have h6 : (5 * m + 2) * (2 * m - 1) < 10 * m * m := by
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hj, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    nlinarith
  have h7 : m * (β * R) ≤ (2 * r + 1) * (2 * (R * esc D B a)) := by
    calc m * (β * R) ≤ m * ((2 * r + 1) * β') := Nat.mul_le_mul_left _ h3
      _ ≤ m * ((2 * r + 1) * (2 * B.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (2 * r + 1) * (2 * (m * B.card)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
  have h8 : R * (2 * (2 * r + 1)) * (10 * m * m) ≤ R * (2 * (2 * r + 1)) * esc D B a := by
    calc _ = m * (20 * (2 * r + 1) * m * R) := by ring
      _ ≤ m * (β * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
      _ ≤ _ := h7
      _ = _ := by ring
  have h9 := Nat.le_of_mul_le_mul_left h8 (Nat.mul_pos (by omega) (by omega))
  omega


/-- **The forest, if balls grow.** `Z` is an even set of points, and a group `E` with `|E| = |Z|` maps it to
itself. The other points are connected. Every point of `Z` has at least two, and every point at most
`ν ≤ m/2r` neighbours in `Z`. -/
theorem forest_of_growth [Fintype G] (H : Free2 a b c D m) {Z : Finset (G ⧸ D)} {E : Subgroup G}
    (hE : ∀ e ∈ E, ∀ p ∈ Z, e • p ∈ Z) (hEc : Nat.card E = Z.card)
    (h2 : ∀ p ∈ Z, 2 ≤ (Z.filter fun q => Arc a D p q).card) {r : ℕ} (hr : 2 ≤ r) (hm : 15 ≤ m)
    (hmr : 15 * r ≤ 2 * m) (hν : 2 * r * ν ≤ m) (hZ2 : 2 ≤ Z.card) (hZ : Even Z.card)
    (hv : Even (Nat.card (G ⧸ D))) (hn : ∀ p, (Z.filter fun q => Arc a D p q).card ≤ ν)
    (hconn : ∀ A : Finset (G ⧸ D), Disjoint A Z → A.Nonempty → fi a D Z A = 0 → ∀ x, x ∉ Z → x ∈ A)
    (hb : 20 * (2 * r + 1) * m ≤ (ball a D ((1 : G) : G ⧸ D) r).card ∨
      ∀ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p ≤ r) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  rcases Order4.forest_or_part H.toPts hv hZ hs with h | ⟨N, hN⟩
  · exact h
  exfalso
  have hν4 : 4 * ν ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega)) hν
  have B0 := toSysB H hs (by omega) (by omega) hZ2 hv hn
  have hmq : (15 : ℚ) ≤ m := by exact_mod_cast hm
  have hνq : 4 * (ν : ℚ) ≤ m := by exact_mod_cast hν4
  obtain ⟨A, A', dA, dA', c1, c2, c3, c4⟩ := two_sets B0 hmq hνq N hN fun A hA h0 h1 => by
    rw [eU_fi H hA] at h1
    exact hconn A hA h0 (by have : (fi a D Z A : ℚ) ≤ (0 : ℕ) := by simpa using h1
                            exact Nat.le_zero.1 (by exact_mod_cast this))
  rw [eU_fi H dA] at c4
  have c4 : fi a D Z A ≤ 5 * m + 2 := by
    have : (fi a D Z A : ℚ) < (5 * m + 3 : ℕ) := by push_cast; linarith
    have : fi a D Z A < 5 * m + 3 := by exact_mod_cast this
    omega
  have c1 : m + 8 ≤ 2 * A.card := by
    have : ((m + 8 : ℕ) : ℚ) ≤ (2 * A.card : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have c2 : m + 8 ≤ 2 * A'.card := by
    have : ((m + 8 : ℕ) : ℚ) ≤ (2 * A'.card : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have c5 : (A' \ A).card ≤ (Zᶜ \ A).card := card_le_card (sdiff_subset_sdiff
    (fun x hx => mem_compl.2 (disjoint_left.1 dA' hx)) (Subset.refl _))
  have c6 := card_inter_add_card_sdiff A' A
  rw [inter_comm] at c6
  obtain ⟨B, dB, b1, b2, b3, hmin⟩ := exists_min (a := a) (m := m) H.a2 dA (by omega) (by omega)
  have b3 := b3.trans c4
  -- `B` is not small
  have hBs : 27 * m + 20 < 20 * B.card := by
    have h3 := eU_deg B0 dB
    rw [eU_fi H dB] at h3
    have h4 : (fi a D Z B : ℚ) ≤ 5 * m + 2 := by exact_mod_cast b3
    have h5 : (m : ℚ) ≤ 2 * B.card := by exact_mod_cast b1
    have h6 : (B.card : ℚ) * ((7 / 4 * m + 1) - B.card) ≤ 5 * m + 2 := by
      have := mul_le_mul_of_nonneg_left (show (7 / 4 * m + 1 - B.card : ℚ) ≤ 2 * m + 1 - ν - B.card by linarith)
        (by positivity : (0 : ℚ) ≤ B.card)
      linarith
    have h7 := conc h6 (a := 2 / 5 * m) (by linarith) (by nlinarith)
    have : ((27 * m + 20 : ℕ) : ℚ) < (20 * B.card : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hU : (Zᶜ \ B).card + B.card = Zᶜ.card :=
    card_sdiff_add_card_eq_card fun x hx => mem_compl.2 (disjoint_left.1 dB hx)
  have hfpos : 0 < fi a D Z B := by
    rcases Nat.eq_zero_or_pos (fi a D Z B) with h | h
    swap
    · exact h
    exfalso
    have h3 := hconn B dB (card_pos.1 (by omega)) h
    have h4 : (Zᶜ \ B).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx =>
      (mem_sdiff.1 hx).2 (h3 x (mem_compl.1 (mem_sdiff.1 hx).1)))
    omega
  have hout := out_le (m := m) H.a2 hE hEc H.cardD h2 dB hfpos fun e he p hp hp' =>
    translate (m := m) H.a2 hE dB (by omega) b2 hmin he hp hp'
  -- edges to `Z`, by the neighbours
  have hout' : out a D B Z ≤ B.card * ν := by
    have h3 := zeta_le B0 dB
    have h4 : μ (1 / 6 : ℚ) (fun t => nZ (tri a b D) Z t * np (tri a b D) B t) = out a D B Z := by
      rw [μ, sum_congr rfl fun g _ => by rw [← np_Z, mul_comm], cross₂ H dB]
      push_cast; ring
    rw [h4] at h3
    exact_mod_cast h3
  have hvB : 2 * B.card ≤ Nat.card (G ⧸ D) := by
    have := card_le_univ (Zᶜ : Finset (G ⧸ D))
    rw [Nat.card_eq_fintype_card]; omega
  exact no_set H hr hm hmr hν dB hvB b3 hBs hout hout' hb

end LargeOdd
