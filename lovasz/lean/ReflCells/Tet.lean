import ReflCubic.Count

/-! Points and cells: every point is in three cells, a cell has four points, two points are in at most one cell, and
three points that are pairwise in a common cell are in one cell. Regions of the complement of a set of points. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

variable {P V : Type u} [Fintype P] [Fintype V]

/-- the number of pairs of points of a cell that a set separates -/
noncomputable def cut (𝓚 : Finset (Finset P)) (A : Finset P) : ℕ := ∑ κ ∈ 𝓚, (κ ∩ A).card * (4 - (κ ∩ A).card)

/-- The conditions on points and cells. -/
structure Tet (𝓚 : Finset (Finset P)) : Prop where
  c4 : ∀ κ ∈ 𝓚, κ.card = 4
  d3 : ∀ p, (𝓚.filter fun κ => p ∈ κ).card = 3
  one : ∀ κ ∈ 𝓚, ∀ κ' ∈ 𝓚, ∀ p q, p ≠ q → p ∈ κ → q ∈ κ → p ∈ κ' → q ∈ κ' → κ = κ'
  tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ κ ∈ 𝓚, ∀ κ₁ ∈ 𝓚, ∀ κ₂ ∈ 𝓚, x ∈ κ → y ∈ κ → x ∈ κ₁ → z ∈ κ₁ →
    y ∈ κ₂ → z ∈ κ₂ → z ∈ κ
  cut2 : ∀ A : Finset P, 2 ≤ A.card → 2 ≤ Aᶜ.card → 16 ≤ cut 𝓚 A
  cut5 : ∀ A : Finset P, 5 ≤ A.card → 5 ≤ Aᶜ.card → 28 ≤ cut 𝓚 A

/-- The conditions on the bags: a bag `C` with two points, or equal to a cell, and bags with one point or with two
points that are in a cell with a point of `C`; the latter points form `M`. -/
structure Bg (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) : Prop where
  surj : Function.Surjective bag
  C2 : 2 ≤ C.card
  C4 : C.card = 2 ∨ C.card = 4 ∧ C ∈ 𝓚
  Cb : ∀ p ∈ C, ∀ q, bag q = bag p ↔ q ∈ C
  pr : ∀ p q, p ≠ q → bag p = bag q → p ∉ C → p ∈ M ∧ ∃ κ ∈ 𝓚, p ∈ κ ∧ q ∈ κ ∧ ∃ c ∈ C, c ∈ κ
  le2 : ∀ p, p ∉ C → ∀ q q', q ≠ p → q' ≠ p → bag q = bag p → bag q' = bag p → q = q'
  mt : ∀ p ∈ M, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p
  few : M.card ≤ 8
  tr3 : ∀ κ ∈ 𝓚, ∀ x ∈ κ, ∀ y ∈ κ, ∀ z ∈ κ, x ≠ y → x ≠ z → y ≠ z → x ∈ M → y ∈ M → z ∈ M → ∃ c ∈ C, c ∈ κ

variable {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P}

/-- the points that are in a cell with `p` -/
noncomputable def star (𝓚 : Finset (Finset P)) (p : P) : Finset P := (𝓚.filter fun κ => p ∈ κ).biUnion id

lemma mem_star {p q : P} : q ∈ star 𝓚 p ↔ ∃ κ ∈ 𝓚, p ∈ κ ∧ q ∈ κ := by simp [star, and_assoc]

/-- the cells that meet `A` -/
noncomputable def mt (𝓚 : Finset (Finset P)) (A : Finset P) : Finset (Finset P) := 𝓚.filter fun κ => ∃ p ∈ κ, p ∈ A

lemma mem_mt {A κ : Finset P} : κ ∈ mt 𝓚 A ↔ κ ∈ 𝓚 ∧ ∃ p ∈ κ, p ∈ A := by simp [mt]

section
variable (H : Tet 𝓚)
include H

lemma Tet.sum_card (W : Finset P) : ∑ κ ∈ 𝓚, (κ ∩ W).card = 3 * W.card := by
  have h1 : ∀ κ ∈ 𝓚, (κ ∩ W).card = ∑ p ∈ W, if p ∈ κ then 1 else 0 := fun κ _ => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter, H.d3]

lemma Tet.card_star (p : P) : (star 𝓚 p).card = 10 := by
  have h1 : star 𝓚 p = insert p ((𝓚.filter fun κ => p ∈ κ).biUnion fun κ => κ.erase p) := by
    ext q
    rw [mem_star, mem_insert, mem_biUnion]
    constructor
    · rintro ⟨κ, h, hp, hq⟩
      by_cases e : q = p
      · exact Or.inl e
      · exact Or.inr ⟨κ, mem_filter.2 ⟨h, hp⟩, mem_erase.2 ⟨e, hq⟩⟩
    · rintro (rfl | ⟨κ, h, hq⟩)
      · obtain ⟨κ, h⟩ := card_pos.1 (by rw [H.d3 q]; norm_num : 0 < (𝓚.filter fun κ => q ∈ κ).card)
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact ⟨κ, h1, h2, h2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact ⟨κ, h1, h2, mem_of_mem_erase hq⟩
  rw [h1, card_insert_of_notMem (by simp), card_biUnion, sum_congr rfl fun κ hκ => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hκ
    rw [card_erase_of_mem h2, H.c4 κ h1], sum_const, H.d3]
  · rfl
  intro κ hκ κ' hκ' hne
  rw [Function.onFun, disjoint_left]
  intro q hq hq'
  obtain ⟨h1, h2⟩ := mem_filter.1 hκ
  obtain ⟨h3, h4⟩ := mem_filter.1 hκ'
  obtain ⟨h5, h6⟩ := mem_erase.1 hq
  exact hne (H.one κ h1 κ' h3 p q h5.symm h2 h6 h4 (mem_of_mem_erase hq'))

/-- Two points are in at most one common cell. -/
lemma Tet.common {p q : P} (h : p ≠ q) : ((𝓚.filter fun κ => p ∈ κ) ∩ 𝓚.filter fun κ => q ∈ κ).card ≤ 1 := by
  rw [card_le_one]
  intro κ h1 κ' h2
  simp only [mem_inter, mem_filter] at h1 h2
  exact H.one κ h1.1.1 κ' h2.1.1 p q h h1.1.2 h1.2.2 h2.1.2 h2.2.2

/-- **A region**: cells that meet `A` are in `A ∪ S`. -/
lemma Tet.region {A S : Finset P} (h0 : A.Nonempty) (hd : Disjoint A S) (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S)
    (h5 : A.card ≤ 4 ∨ 5 ≤ Aᶜ.card) :
    9 ≤ ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card ∧ (2 ≤ A.card → 10 ≤ ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card) := by
  have e4 : ∀ κ ∈ mt 𝓚 A, (κ ∩ A).card + (κ ∩ S).card = 4 := fun κ hκ => by
    rw [← H.c4 κ (mem_mt.1 hκ).1, ← card_union_of_disjoint, ← inter_union_distrib_left, inter_eq_left.2 (hcl κ hκ)]
    exact hd.mono inter_subset_right inter_subset_right
  have off : ∀ κ ∈ 𝓚, κ ∉ mt 𝓚 A → (κ ∩ A).card = 0 := fun κ hκ h => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    exact h (mem_mt.2 ⟨hκ, p, (mem_inter.1 hp).1, (mem_inter.1 hp).2⟩)
  have hsub : mt 𝓚 A ⊆ 𝓚 := filter_subset _ _
  by_cases h4 : A.card ≤ 4
  · have h1 : ∑ κ ∈ mt 𝓚 A, (κ ∩ A).card = 3 * A.card := by
      rw [← H.sum_card A]
      exact sum_subset hsub off
    have h2 := sum_congr rfl e4
    rw [sum_add_distrib, h1, sum_const, smul_eq_mul] at h2
    have sb : ∀ p ∈ A, (𝓚.filter fun κ => p ∈ κ) ⊆ mt 𝓚 A := fun p hp κ hκ => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hκ
      exact mem_mt.2 ⟨h1, p, h2, hp⟩
    obtain ⟨p, hp⟩ := h0
    have n1 := card_le_card (sb p hp)
    rw [H.d3] at n1
    have hpos := card_pos.2 ⟨p, hp⟩
    by_cases h6 : 2 ≤ A.card
    · obtain ⟨q, hq, hqp⟩ := exists_mem_ne h6 p
      have c1 := H.common hqp.symm
      have c2 := card_union_add_card_inter (𝓚.filter fun κ => p ∈ κ) (𝓚.filter fun κ => q ∈ κ)
      rw [H.d3, H.d3] at c2
      have n2 := card_le_card (union_subset (sb p hp) (sb q hq))
      by_cases h7 : 3 ≤ A.card
      · obtain ⟨s, hs⟩ : ((A.erase p).erase q).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨hqp, hq⟩), card_erase_of_mem hp]; omega
        obtain ⟨hsq, hs⟩ := mem_erase.1 hs
        obtain ⟨hsp, hs⟩ := mem_erase.1 hs
        have c3 := card_union_add_card_inter ((𝓚.filter fun κ => p ∈ κ) ∪ 𝓚.filter fun κ => q ∈ κ) (𝓚.filter fun κ => s ∈ κ)
        rw [H.d3, union_inter_distrib_right] at c3
        have c4 := card_union_le ((𝓚.filter fun κ => p ∈ κ) ∩ 𝓚.filter fun κ => s ∈ κ)
          ((𝓚.filter fun κ => q ∈ κ) ∩ 𝓚.filter fun κ => s ∈ κ)
        have c5 := H.common hsp.symm
        have c6 := H.common hsq.symm
        have n3 := card_le_card (union_subset (union_subset (sb p hp) (sb q hq)) (sb s hs))
        omega
      · omega
    · omega
  · have h1 := H.cut5 A (by omega) (h5.resolve_left h4)
    have h2 : cut 𝓚 A ≤ 3 * ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card := by
      rw [cut, ← sum_subset hsub fun κ hκ h => by rw [off κ hκ h, zero_mul], mul_sum]
      refine sum_le_sum fun κ hκ => ?_
      have := e4 κ hκ
      generalize (κ ∩ A).card = x at *
      have : x ≤ 4 := by omega
      interval_cases x <;> omega
    omega

/-- The same with few points outside. -/
lemma Tet.region2 {A S : Finset P} (h0 : A.Nonempty) (hd : Disjoint A S) (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S)
    (h5 : 2 ≤ Aᶜ.card) : 6 ≤ ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card := by
  by_cases h4 : A.card ≤ 4
  · have := (H.region h0 hd hcl (Or.inl h4)).1; omega
  have e4 : ∀ κ ∈ mt 𝓚 A, (κ ∩ A).card + (κ ∩ S).card = 4 := fun κ hκ => by
    rw [← H.c4 κ (mem_mt.1 hκ).1, ← card_union_of_disjoint, ← inter_union_distrib_left, inter_eq_left.2 (hcl κ hκ)]
    exact hd.mono inter_subset_right inter_subset_right
  have off : ∀ κ ∈ 𝓚, κ ∉ mt 𝓚 A → (κ ∩ A).card = 0 := fun κ hκ h => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    exact h (mem_mt.2 ⟨hκ, p, (mem_inter.1 hp).1, (mem_inter.1 hp).2⟩)
  have h1 := H.cut2 A (by omega) h5
  have h2 : cut 𝓚 A ≤ 3 * ∑ κ ∈ mt 𝓚 A, (κ ∩ S).card := by
    rw [cut, ← sum_subset (filter_subset _ _ : mt 𝓚 A ⊆ 𝓚) fun κ hκ h => by rw [off κ hκ h, zero_mul], mul_sum]
    refine sum_le_sum fun κ hκ => ?_
    have := e4 κ hκ
    generalize (κ ∩ A).card = x at *
    have : x ≤ 4 := by omega
    interval_cases x <;> omega
  omega

/-- The set outside a region is large, if it has a point that is not in `S`. -/
lemma Tet.out_card {A S : Finset P} (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S) {z : P} (hz : z ∉ A) (hz' : z ∉ S) :
    star 𝓚 z ⊆ Aᶜ ∧ 10 ≤ Aᶜ.card := by
  have : star 𝓚 z ⊆ Aᶜ := fun q hq => by
    obtain ⟨κ, h1, h2, h3⟩ := mem_star.1 hq
    rw [mem_compl]
    intro h
    rcases mem_union.1 (hcl κ (mem_mt.2 ⟨h1, q, h3, h⟩) h2) with h | h
    exacts [hz h, hz' h]
  exact ⟨this, by rw [← H.card_star z]; exact card_le_card this⟩

/-- **Separation.** No set of at most three bags separates a region from `C`. -/
lemma Tet.sep (K : Bg 𝓚 bag C M) {A S : Finset P} (h0 : A.Nonempty) (hd : Disjoint A S)
    (hcl : ∀ κ ∈ mt 𝓚 A, κ ⊆ A ∪ S) (hA : ∀ c ∈ C, c ∉ A) (hS : ∀ c ∈ C, c ∉ S) (h3 : (S.image bag).card ≤ 3) : False := by
  have s6 : S.card ≤ 6 := by
    have : S.card ≤ 2 * (S.image bag).card := by
      refine card_le_mul_card_image _ _ fun v hv => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      by_contra h
      push Not at h
      have h1 : 1 < ((S.filter fun q => bag q = bag p).erase p).card := by
        have h2 : p ∈ S.filter fun q => bag q = bag p := mem_filter.2 ⟨hp, rfl⟩
        rw [card_erase_of_mem h2]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h1
      simp only [mem_erase, mem_filter] at hx hy
      exact hxy (K.le2 p (fun h => hS p h hp) x y hx.1 hy.1 hx.2.2 hy.2.2)
    omega
  have a7 : 5 ≤ A.card := by
    obtain ⟨x, hx⟩ := h0
    have h1 : star 𝓚 x ⊆ A ∪ S := fun q hq => by
      obtain ⟨κ, h1, h2, h3⟩ := mem_star.1 hq
      exact hcl κ (mem_mt.2 ⟨h1, x, h2, hx⟩) h3
    have h2 : (star 𝓚 x ∩ S).card ≤ (S.image bag).card := by
      rw [← card_image_of_injOn (s := star 𝓚 x ∩ S) (f := bag)]
      · exact card_le_card (image_subset_image inter_subset_right)
      intro s hs s' hs' e
      by_contra hne
      obtain ⟨h4, h5⟩ := mem_inter.1 (mem_coe.1 hs)
      obtain ⟨h6, h7⟩ := mem_inter.1 (mem_coe.1 hs')
      obtain ⟨κ₁, a1, a2, a3⟩ := mem_star.1 h4
      obtain ⟨κ₂, b1, b2, b3⟩ := mem_star.1 h6
      obtain ⟨-, κ, c1, c2, c3, c, hc, hc'⟩ := K.pr s s' hne e fun h => hS s h h5
      have xs : ∀ s ∈ S, s ≠ x := fun s h h' => disjoint_left.1 hd hx (h' ▸ h)
      have h8 := H.tri s s' x hne (xs s h5) (xs s' h7) κ c1 κ₁ a1 κ₂ b1 c2 c3 a3 a2 b3 b2
      rcases mem_union.1 (hcl κ (mem_mt.2 ⟨c1, x, h8, hx⟩) hc') with h | h
      exacts [hA c hc h, hS c hc h]
    have h4 : star 𝓚 x ⊆ A ∪ (star 𝓚 x ∩ S) := fun q hq => by
      rcases mem_union.1 (h1 hq) with h | h
      exacts [mem_union_left _ h, mem_union_right _ (mem_inter.2 ⟨hq, h⟩)]
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    rw [H.card_star] at h5
    omega
  set Z := (A ∪ S)ᶜ with hZ
  have mZ : ∀ {z}, z ∈ Z ↔ z ∉ A ∧ z ∉ S := fun {z} => by rw [hZ, mem_compl, mem_union, not_or]
  have sZ : ∀ c ∈ C, star 𝓚 c ⊆ Z ∪ S := fun c hc q hq => by
    have := mem_compl.1 ((H.out_card hcl (hA c hc) (hS c hc)).1 hq)
    by_cases h : q ∈ S
    exacts [mem_union_right _ h, mem_union_left _ (mZ.2 ⟨this, h⟩)]
  have z5 : 5 ≤ Z.card := by
    by_contra hlt
    obtain ⟨c, hc, c', hc', hne⟩ := one_lt_card.1 (by have := K.C2; omega : 1 < C.card)
    have all : ∀ c ∈ C, star 𝓚 c = Z ∪ S := fun c hc => by
      refine eq_of_subset_of_card_le (sZ c hc) ?_
      rw [H.card_star]
      have := card_union_le Z S
      omega
    have h10 : 10 ≤ (Z ∪ S).card := by rw [← all c hc, H.card_star]
    have s3 : 4 < S.card := by have := card_union_le Z S; omega
    have h1 : c' ∈ star 𝓚 c := by
      rw [all c hc, ← all c' hc', mem_star]
      obtain ⟨κ, h⟩ := card_pos.1 (by rw [H.d3 c']; norm_num : 0 < (𝓚.filter fun κ => c' ∈ κ).card)
      obtain ⟨h1, h2⟩ := mem_filter.1 h
      exact ⟨κ, h1, h2, h2⟩
    obtain ⟨κ, k1, k2, k3⟩ := mem_star.1 h1
    have h2 : S ⊆ κ := fun s hs => by
      obtain ⟨κ₁, a1, a2, a3⟩ := mem_star.1 (by rw [all c hc]; exact mem_union_right _ hs : s ∈ star 𝓚 c)
      obtain ⟨κ₂, b1, b2, b3⟩ := mem_star.1 (by rw [all c' hc']; exact mem_union_right _ hs : s ∈ star 𝓚 c')
      exact H.tri c c' s hne (fun h => hS c hc (h ▸ hs)) (fun h => hS c' hc' (h ▸ hs)) κ k1 κ₁ a1 κ₂ b1 k2 k3 a2 a3 b2 b3
    have := card_le_card h2
    rw [H.c4 κ k1] at this
    omega
  have h1 := H.cut5 A a7 (z5.trans (card_le_card fun z hz => mem_compl.2 (mZ.1 hz).1))
  have h2 := H.cut5 Z z5 (a7.trans (card_le_card fun z hz => mem_compl.2 fun h => (mZ.1 h).1 hz))
  have h4 : cut 𝓚 A + cut 𝓚 Z ≤ 3 * ∑ κ ∈ 𝓚, (κ ∩ S).card := by
    rw [cut, cut, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun κ hκ => ?_
    have h5 : (κ ∩ A).card + (κ ∩ S).card + (κ ∩ Z).card = 4 := by
      rw [← H.c4 κ hκ, ← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
        ← card_union_of_disjoint, ← inter_union_distrib_left, hZ, union_compl, inter_univ]
      rw [disjoint_left]; intro z h6 h7
      exact mem_compl.1 (mem_inter.1 h7).2 (mem_inter.1 h6).2
    have h6 : (κ ∩ A).card = 0 ∨ (κ ∩ Z).card = 0 := by
      by_contra h
      push Not at h
      obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero h.1)
      obtain ⟨z, hz⟩ := card_pos.1 (Nat.pos_of_ne_zero h.2)
      rw [mem_inter] at hp hz
      exact mem_compl.1 hz.2 (hcl κ (mem_mt.2 ⟨hκ, p, hp.1, hp.2⟩) hz.1)
    generalize (κ ∩ A).card = x at *
    generalize (κ ∩ Z).card = y at *
    rcases h6 with rfl | rfl
    · have : y ≤ 4 := by omega
      interval_cases y <;> omega
    · have : x ≤ 4 := by omega
      interval_cases x <;> omega
  rw [H.sum_card] at h4
  omega

end

end ReflCells
