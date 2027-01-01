import ReflCells.Count
import ReflCubic.Sys4

/-! Cells from lines: if the lines at every point form closed chains of length three, the lines are the triangles of
tetrahedra. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflMap (At mem_At)
open ReflCubic (crs mem_crs nbs mem_nbs)
open Classical

/-- Few adjacent pairs, if adjacent points have at most two common neighbours. -/
lemma few_pairs {P : Type u} (N : P → Finset P) (hs : ∀ p q, q ∈ N p → p ∈ N q) (B : Finset P)
    (h2 : ∀ p q, q ∈ N p → (N p ∩ N q).card ≤ 2) :
    2 * ∑ p ∈ B, (N p ∩ B).card ≤ B.card * (B.card + 2) := by
  have h1 : ∑ p ∈ B, ∑ q ∈ N p ∩ B, ((N p ∩ B).card + (N q ∩ B).card) ≤ (B.card + 2) * ∑ p ∈ B, (N p ∩ B).card := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    have h3 := card_union_add_card_inter (N p ∩ B) (N q ∩ B)
    have h4 := card_le_card (union_subset (inter_subset_right : N p ∩ B ⊆ B) (inter_subset_right : N q ∩ B ⊆ B))
    have h5 : ((N p ∩ B) ∩ (N q ∩ B)).card ≤ (N p ∩ N q).card :=
      card_le_card fun x hx => by simp only [mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2.1⟩
    have := h2 p q (mem_inter.1 hq).1
    omega
  have h3 : ∑ p ∈ B, ∑ q ∈ N p ∩ B, (N q ∩ B).card = ∑ p ∈ B, ∑ q ∈ N p ∩ B, (N p ∩ B).card := by
    have e : ∀ g : P → P → ℕ, ∑ p ∈ B, ∑ q ∈ N p ∩ B, g p q = ∑ p ∈ B, ∑ q ∈ B, if q ∈ N p then g p q else 0 := by
      intro g
      refine sum_congr rfl fun p _ => ?_
      rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
    rw [e, e, sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : q ∈ N p
    · rw [ite_eq_left h, ite_eq_left (hs _ _ h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hs _ _ h')]
  simp only [sum_add_distrib] at h1
  rw [h3] at h1
  simp only [sum_const, smul_eq_mul] at h1
  have h4 : (∑ p ∈ B, (N p ∩ B).card) * ∑ p ∈ B, (N p ∩ B).card ≤ B.card * ∑ p ∈ B, (N p ∩ B).card * (N p ∩ B).card := by
    have h5 : ∑ p ∈ B, ∑ q ∈ B, 2 * ((N p ∩ B).card * (N q ∩ B).card) ≤
        ∑ p ∈ B, ∑ q ∈ B, ((N p ∩ B).card * (N p ∩ B).card + (N q ∩ B).card * (N q ∩ B).card) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => by nlinarith [two_mul_le_add_sq (N p ∩ B).card (N q ∩ B).card]
    simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul] at h5
    have h6 : ∑ p ∈ B, B.card * ((N p ∩ B).card * (N p ∩ B).card) = ∑ p ∈ B, (N p ∩ B).card * (B.card * (N p ∩ B).card) :=
      sum_congr rfl fun p _ => by ring
    rw [← mul_sum] at h6
    omega
  generalize ∑ p ∈ B, (N p ∩ B).card = s at *
  generalize ∑ p ∈ B, (N p ∩ B).card * (N p ∩ B).card = z at *
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; omega
  refine Nat.le_of_mul_le_mul_right ?_ h
  calc 2 * s * s = 2 * (s * s) := by ring
    _ ≤ 2 * (B.card * z) := Nat.mul_le_mul_left _ h4
    _ = B.card * (z + z) := by ring
    _ ≤ B.card * ((B.card + 2) * s) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}

/-- The conditions on the lines. -/
structure Lns (tr : T → Finset P) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (At tr p).card = 9
  two : ∀ p q t, p ≠ q → p ∈ tr t → q ∈ tr t → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card = 2
  com : ∀ p q, q ∈ nbs tr p → (nbs tr p ∩ nbs tr q).card ≤ 2
  tet : ∀ t, ∀ p ∈ tr t, ∃ s, s ∉ tr t ∧ ∀ q ∈ tr t, q ≠ p → ∃ t', p ∈ tr t' ∧ q ∈ tr t' ∧ s ∈ tr t'
  cut2 : ∀ A : Finset P, 2 ≤ A.card → 2 ≤ Aᶜ.card → 16 ≤ (crs tr A).card
  cut5 : ∀ A : Finset P, 5 ≤ A.card → 5 ≤ Aᶜ.card → 28 ≤ (crs tr A).card

/-- four points, every three of them on a line -/
noncomputable def cells (tr : T → Finset P) : Finset (Finset P) := univ.filter fun κ => κ.card = 4 ∧
  ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, p ≠ q → p ≠ r → q ≠ r → ∃ t, p ∈ tr t ∧ q ∈ tr t ∧ r ∈ tr t

lemma mem_cells {κ : Finset P} : κ ∈ cells tr ↔ κ.card = 4 ∧
    ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, p ≠ q → p ≠ r → q ≠ r → ∃ t, p ∈ tr t ∧ q ∈ tr t ∧ r ∈ tr t := by simp [cells]

lemma nbs_symm {p q : P} (h : q ∈ nbs tr p) : p ∈ nbs tr q := by
  obtain ⟨h1, t, h2, h3⟩ := mem_nbs.1 h
  exact mem_nbs.2 ⟨h1.symm, t, h3, h2⟩

section
variable (H : Lns tr)
include H

omit H in
/-- Points of a cell are neighbours. -/
lemma cell_nbs {κ : Finset P} (hκ : κ ∈ cells tr) {p q : P} (hp : p ∈ κ) (hq : q ∈ κ) (h : p ≠ q) : q ∈ nbs tr p := by
  obtain ⟨h1, h2⟩ := mem_cells.1 hκ
  obtain ⟨r, hr⟩ : ((κ.erase p).erase q).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨h.symm, hq⟩), card_erase_of_mem hp]; omega
  simp only [mem_erase] at hr
  obtain ⟨t, t1, t2, -⟩ := h2 p hp q hq r hr.2.2 h hr.2.1.symm hr.1.symm
  exact mem_nbs.2 ⟨h.symm, t, t1, t2⟩

/-- A cell from two of its points. -/
lemma Lns.cell_eq {κ : Finset P} (hκ : κ ∈ cells tr) {p q : P} (hp : p ∈ κ) (hq : q ∈ κ) (h : p ≠ q) :
    (κ.erase p).erase q = nbs tr p ∩ nbs tr q := by
  refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · simp only [mem_erase] at hr
    exact mem_inter.2 ⟨cell_nbs hκ hp hr.2.2 hr.2.1.symm, cell_nbs hκ hq hr.2.2 hr.1.symm⟩
  · rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, hq⟩), card_erase_of_mem hp, (mem_cells.1 hκ).1]
    exact H.com p q (cell_nbs hκ hp hq h)

lemma Lns.tri {κ : Finset P} (hκ : κ ∈ cells tr) {p q r : P} (hp : p ∈ κ) (hq : q ∈ κ) (h : p ≠ q)
    (h1 : r ∈ nbs tr p) (h2 : r ∈ nbs tr q) : r ∈ κ := by
  have : r ∈ (κ.erase p).erase q := by rw [H.cell_eq hκ hp hq h]; exact mem_inter.2 ⟨h1, h2⟩
  exact mem_of_mem_erase (mem_of_mem_erase this)

/-- **Every line is in a cell.** -/
lemma Lns.ex_cell (t : T) : ∃ κ ∈ cells tr, tr t ⊆ κ := by
  obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := card_eq_three.1 (H.card3 t)
  have hx : x ∈ tr t := by rw [e]; simp
  have hy : y ∈ tr t := by rw [e]; simp
  have hz : z ∈ tr t := by rw [e]; simp
  obtain ⟨s, hs, h1⟩ := H.tet t x hx
  obtain ⟨s', hs', h2⟩ := H.tet t y hy
  have hs1 := hs
  rw [e] at hs1
  simp only [mem_insert, mem_singleton, not_or] at hs1
  have hs2 := hs'
  rw [e] at hs2
  simp only [mem_insert, mem_singleton, not_or] at hs2
  obtain ⟨t₁, a1, a2, a3⟩ := h1 y hy hxy.symm
  obtain ⟨t₂, b1, b2, b3⟩ := h1 z hz hxz.symm
  obtain ⟨t₃, c1, c2, c3⟩ := h2 x hx hxy
  obtain ⟨t₄, d1, d2, d3⟩ := h2 z hz hyz.symm
  have hss : s' = s := by
    by_contra hne
    have h3 : ({z, s, s'} : Finset P) ⊆ nbs tr x ∩ nbs tr y := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact mem_inter.2 ⟨mem_nbs.2 ⟨hxz.symm, t, hx, hz⟩, mem_nbs.2 ⟨hyz.symm, t, hy, hz⟩⟩
      · exact mem_inter.2 ⟨mem_nbs.2 ⟨hs1.1, t₁, a1, a3⟩, mem_nbs.2 ⟨hs1.2.1, t₁, a2, a3⟩⟩
      · exact mem_inter.2 ⟨mem_nbs.2 ⟨hs2.1, t₃, c2, c3⟩, mem_nbs.2 ⟨hs2.2.1, t₃, c1, c3⟩⟩
    have h4 := (card_le_card h3).trans (H.com x y (mem_nbs.2 ⟨hxy.symm, t, hx, hy⟩))
    rw [card_insert_of_notMem, card_pair (Ne.symm hne)] at h4
    · omega
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hs1.2.2 h.symm, fun h => hs2.2.2 h.symm⟩
  subst hss
  refine ⟨insert s' (tr t), mem_cells.2 ⟨by rw [card_insert_of_notMem hs, H.card3], ?_⟩, subset_insert _ _⟩
  rw [e]
  intro p hp q hq r hr h3 h4 h5
  simp only [mem_insert, mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl h3
    | exact absurd rfl h4
    | exact absurd rfl h5
    | exact ⟨t, by assumption, by assumption, by assumption⟩
    | exact ⟨t₁, by assumption, by assumption, by assumption⟩
    | exact ⟨t₂, by assumption, by assumption, by assumption⟩
    | exact ⟨t₄, by assumption, by assumption, by assumption⟩

lemma Lns.ex_nb {p q : P} (h : q ∈ nbs tr p) : ∃ κ ∈ cells tr, p ∈ κ ∧ q ∈ κ := by
  obtain ⟨-, t, h1, h2⟩ := mem_nbs.1 h
  obtain ⟨κ, h3, h4⟩ := H.ex_cell t
  exact ⟨κ, h3, h4 h1, h4 h2⟩

lemma Lns.card_nbs (p : P) : (nbs tr p).card = 9 := by
  have h1 : ∑ t ∈ At tr p, ((tr t).erase p).card = ∑ q ∈ nbs tr p, ((At tr p).filter fun t => q ∈ tr t).card := by
    have e : ∀ t ∈ At tr p, ((tr t).erase p).card = ∑ q ∈ nbs tr p, if q ∈ tr t then 1 else 0 := by
      intro t ht
      rw [← card_filter]
      congr 1; ext q
      rw [mem_erase, mem_filter, mem_nbs]
      exact ⟨fun h => ⟨⟨h.1, t, mem_At.1 ht, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [sum_congr rfl e, sum_comm]
    exact sum_congr rfl fun q _ => by rw [card_filter]
  have h2 : ∀ q ∈ nbs tr p, ((At tr p).filter fun t => q ∈ tr t).card = 2 := by
    intro q hq
    obtain ⟨h3, t, h4, h5⟩ := mem_nbs.1 hq
    rw [← H.two p q t h3.symm h4 h5]
    congr 1; ext t; simp [mem_At]
  have h3 : ∀ t ∈ At tr p, ((tr t).erase p).card = 2 := fun t ht => by rw [card_erase_of_mem (mem_At.1 ht), H.card3]
  rw [sum_congr rfl h2, sum_congr rfl h3, sum_const, sum_const, H.deg, smul_eq_mul, smul_eq_mul] at h1
  omega

lemma Lns.one {κ κ' : Finset P} (hκ : κ ∈ cells tr) (hκ' : κ' ∈ cells tr) {p q : P} (h : p ≠ q) (h1 : p ∈ κ) (h2 : q ∈ κ)
    (h3 : p ∈ κ') (h4 : q ∈ κ') : κ = κ' := by
  rw [← insert_erase h1, ← insert_erase (mem_erase.2 ⟨h.symm, h2⟩), H.cell_eq hκ h1 h2 h,
    ← H.cell_eq hκ' h3 h4 h, insert_erase (mem_erase.2 ⟨h.symm, h4⟩), insert_erase h3]

lemma Lns.d3 (p : P) : ((cells tr).filter fun κ => p ∈ κ).card = 3 := by
  have h1 : nbs tr p = ((cells tr).filter fun κ => p ∈ κ).biUnion fun κ => κ.erase p := by
    ext q
    rw [mem_biUnion]
    constructor
    · intro hq
      obtain ⟨κ, h1, h2, h3⟩ := H.ex_nb hq
      exact ⟨κ, mem_filter.2 ⟨h1, h2⟩, mem_erase.2 ⟨(mem_nbs.1 hq).1, h3⟩⟩
    · rintro ⟨κ, h1, h2⟩
      obtain ⟨h1, h3⟩ := mem_filter.1 h1
      obtain ⟨h4, h5⟩ := mem_erase.1 h2
      exact cell_nbs h1 h3 h5 h4.symm
  have h2 := H.card_nbs p
  rw [h1, card_biUnion, sum_congr rfl fun κ hκ => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hκ
    rw [card_erase_of_mem h2, (mem_cells.1 h1).1], sum_const, smul_eq_mul] at h2
  · omega
  intro κ hκ κ' hκ' hne
  rw [Function.onFun, disjoint_left]
  intro q hq hq'
  obtain ⟨h1, h2⟩ := mem_filter.1 hκ
  obtain ⟨h3, h4⟩ := mem_filter.1 hκ'
  obtain ⟨h5, h6⟩ := mem_erase.1 hq
  exact hne (H.one h1 h3 h5.symm h2 h6 h4 (mem_of_mem_erase hq'))

/-- The lines that a set cuts. -/
lemma Lns.crs_le (A : Finset P) : (crs tr A).card ≤ cut (cells tr) A := by
  set E := (A ×ˢ Aᶜ).filter fun x => x.2 ∈ nbs tr x.1 with hE
  have h1 : 2 * (crs tr A).card ≤ 2 * E.card := by
    have e1 : ∀ t ∈ crs tr A, 2 ≤ ∑ x ∈ E, if x.1 ∈ tr t ∧ x.2 ∈ tr t then 1 else 0 := by
      intro t ht
      obtain ⟨⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_crs.1 ht
      have hpq : p ≠ q := fun h => hqA (h ▸ hpA)
      rw [← card_filter]
      obtain ⟨r, hr⟩ : (((tr t).erase p).erase q).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨hpq.symm, hq⟩), card_erase_of_mem hp, H.card3]; norm_num
      obtain ⟨hrq, hr⟩ := mem_erase.1 hr
      obtain ⟨hrp, hr⟩ := mem_erase.1 hr
      have mE : ∀ x ∈ tr t, ∀ y ∈ tr t, x ∈ A → y ∉ A → (x, y) ∈ E.filter fun x => x.1 ∈ tr t ∧ x.2 ∈ tr t := by
        intro x hx y hy hxA hyA
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hxA, mem_compl.2 hyA⟩,
          mem_nbs.2 ⟨fun h => hyA (by change y = x at h; rw [h]; exact hxA), t, hx, hy⟩⟩, hx, hy⟩
      by_cases hrA : r ∈ A
      · have : ({(p, q), (r, q)} : Finset (P × P)) ⊆ E.filter fun x => x.1 ∈ tr t ∧ x.2 ∈ tr t := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [mE p hp q hq hpA hqA, mE r hr q hq hrA hqA]
        rw [← card_pair (show (p, q) ≠ (r, q) from fun h => hrp (congrArg Prod.fst h).symm)]
        exact card_le_card this
      · have : ({(p, q), (p, r)} : Finset (P × P)) ⊆ E.filter fun x => x.1 ∈ tr t ∧ x.2 ∈ tr t := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [mE p hp q hq hpA hqA, mE p hp r hr hpA hrA]
        rw [← card_pair (show (p, q) ≠ (p, r) from fun h => hrq (congrArg Prod.snd h).symm)]
        exact card_le_card this
    have e2 := card_nsmul_le_sum _ _ _ e1
    rw [sum_comm, smul_eq_mul, mul_comm] at e2
    refine e2.trans ?_
    rw [mul_comm 2, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← card_filter]
    obtain ⟨h1, t, h2, h3⟩ := mem_nbs.1 (mem_filter.1 hx).2
    rw [← H.two x.1 x.2 t h1.symm h2 h3]
    exact card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩
  have h2 : E ⊆ (cells tr).biUnion fun κ => (κ ∩ A) ×ˢ (κ ∩ Aᶜ) := by
    intro x hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    obtain ⟨h5, h6⟩ := mem_product.1 h3
    obtain ⟨κ, h7, h8, h9⟩ := H.ex_nb h4
    exact mem_biUnion.2 ⟨κ, h7, mem_product.2 ⟨mem_inter.2 ⟨h8, h5⟩, mem_inter.2 ⟨h9, h6⟩⟩⟩
  have h3 := (card_le_card h2).trans card_biUnion_le
  refine (Nat.le_of_mul_le_mul_left h1 two_pos).trans (h3.trans (le_of_eq (sum_congr rfl fun κ hκ => ?_)))
  rw [card_product]
  have h4 := card_sdiff_add_card_inter κ A
  rw [(mem_cells.1 hκ).1] at h4
  have h5 : κ ∩ Aᶜ = κ \ A := by ext; simp
  rw [h5, show (κ \ A).card = 4 - (κ ∩ A).card by omega]

/-- **The cells.** -/
theorem Lns.toTet : Tet (cells tr) :=
  ⟨fun _ hκ => (mem_cells.1 hκ).1, H.d3, fun _ h1 _ h2 _ _ h h3 h4 h5 h6 => H.one h1 h2 h h3 h4 h5 h6,
    fun _ _ _ h1 h2 h3 _ k1 _ k2 _ k3 a1 a2 a3 a4 a5 a6 =>
      H.tri k1 a1 a2 h1 (cell_nbs k2 a3 a4 h2) (cell_nbs k3 a5 a6 h3),
    fun A h1 h2 => (H.cut2 A h1 h2).trans (H.crs_le A), fun A h1 h2 => (H.cut5 A h1 h2).trans (H.crs_le A)⟩

end

end ReflCells
