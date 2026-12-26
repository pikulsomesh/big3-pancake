import SmallOrders.Conn
import HardCase.Spread

/-! From expansion of the Cayley graph for `ab`, `ac` and their inverses to expansion of the points. -/

open Finset
open Classical

namespace SmallOrders

open HardCase (CayExpands)

universe u

/-- `w`, `v` and their inverses -/
noncomputable def gset {Q : Type*} [Group Q] (w v : Q) : Finset Q := {w, v, w⁻¹, v⁻¹}

lemma gset_card {Q : Type*} [Group Q] (w v : Q) : (gset w v).card ≤ 4 := card_le_four

lemma gset_map {Q Q' : Type*} [Group Q] [Group Q'] (φ : Q →* Q') (w v : Q) :
    (gset w v).image φ = gset (φ w) (φ v) := by
  simp [gset, image_insert]

lemma gset_symm {Q : Type*} [Group Q] {w v : Q} : ∀ x ∈ gset w v, x⁻¹ ∈ gset w v := by
  intro x hx
  simp only [gset, mem_insert, mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp

variable {G : Type u} [Group G] [Fintype G] {a b c : G}

/-- The elements with sign 1 over a set of points are half of all elements over it. -/
lemma half {D : Subgroup G} {χ : G →* ℤˣ} (hb : χ b = -1) (hb2 : b * b = 1) (hbD : b ∈ D) (X : Finset (G ⧸ D)) :
    2 * (univ.filter fun g : G => χ g = 1 ∧ (g : G ⧸ D) ∈ X).card = X.card * Nat.card D := by
  rw [← card_over X, two_mul]
  have h1 : (univ.filter fun g : G => χ g = 1 ∧ (g : G ⧸ D) ∈ X).card =
      (univ.filter fun g : G => ¬ χ g = 1 ∧ (g : G ⧸ D) ∈ X).card := by
    have hm : ∀ g : G, ((g * b : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem _ hbD
    refine card_bij (fun g _ => g * b) ?_ ?_ ?_
    · intro g hg
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
      refine mem_filter.2 ⟨mem_univ _, ?_, by rwa [hm]⟩
      rw [map_mul, h1, hb]; decide
    · intro x _ y _ h; exact mul_right_cancel h
    · intro g hg
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
      refine ⟨g * b, mem_filter.2 ⟨mem_univ _, ?_, by rwa [hm]⟩, by rw [mul_assoc, hb2, mul_one]⟩
      rw [map_mul, (Int.units_eq_one_or _).resolve_left h1, hb]; decide
  nth_rewrite 2 [h1]
  rw [← card_union_of_disjoint]
  · congr 1; ext g
    simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  · rw [disjoint_left]; intro g hg hg'
    exact (mem_filter.1 hg').2.1 (mem_filter.1 hg).2.1

lemma closure_even (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {χ : G →* ℤˣ} (ha : χ a = -1) (hb : χ b = -1) (hc : χ c = -1)
    (g : G) : g ∈ Subgroup.closure (gset (a * b) (a * c) : Set G) ↔ χ g = 1 := by
  set K := Subgroup.closure (gset (a * b) (a * c) : Set G) with hK
  have kb : a * b ∈ K := Subgroup.subset_closure (by simp [gset])
  have kc : a * c ∈ K := Subgroup.subset_closure (by simp [gset])
  have kb' : b * a ∈ K := by
    have := K.inv_mem kb
    rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left ha2, inv_eq_of_mul_eq_one_left hb2] at this
  have kc' : c * a ∈ K := by
    have := K.inv_mem kc
    rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left ha2, inv_eq_of_mul_eq_one_left hc2] at this
  have h1 : ∀ x ∈ K, χ x = 1 := by
    intro x hx
    have : K ≤ χ.ker := by
      rw [hK, Subgroup.closure_le]
      intro y hy
      simp only [gset, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc]
    exact this hx
  refine ⟨h1 g, fun hg => ?_⟩
  have key : ∀ g ∈ Subgroup.closure ({a, b, c} : Set G), g ∈ K ∨ g * a ∈ K := by
    have hs : ∀ s ∈ ({a, b, c} : Set G), ∀ g, (g ∈ K ∨ g * a ∈ K) → (g * s ∈ K ∨ g * s * a ∈ K) := by
      intro s hs g hg
      have t1 : s * a ∈ K := by
        rcases hs with rfl | rfl | rfl
        exacts [by rw [ha2]; exact K.one_mem, kb', kc']
      have t2 : a * s ∈ K := by
        rcases hs with rfl | rfl | rfl
        exacts [by rw [ha2]; exact K.one_mem, kb, kc]
      rcases hg with hg | hg
      · right; rw [mul_assoc]; exact K.mul_mem hg t1
      · left
        have := K.mul_mem hg t2
        rwa [mul_assoc, ← mul_assoc a, ha2, one_mul] at this
    intro g hg
    induction hg using Subgroup.closure_induction_right with
    | one => exact Or.inl K.one_mem
    | mul_right x _ s h ih => exact hs s h x ih
    | mul_inv_cancel x _ s h ih =>
      have : s⁻¹ = s := by
        rcases h with rfl | rfl | rfl
        exacts [inv_eq_of_mul_eq_one_left ha2, inv_eq_of_mul_eq_one_left hb2, inv_eq_of_mul_eq_one_left hc2]
      rw [this]; exact hs s h x ih
  rcases key g (by rw [hgen]; trivial) with h | h
  · exact h
  · exfalso
    have := h1 _ h
    rw [map_mul, hg, ha] at this
    exact absurd this (by decide)

lemma exp_of_cay (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1) (hb1 : b ≠ 1)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {χ : G →* ℤˣ} (ha : χ a = -1) (hb : χ b = -1) (hc : χ c = -1)
    {ε : ℝ} (hε : 0 < ε) (h : CayExpands (gset (a * b) (a * c)) ε) {D : Subgroup G} (hbD : b ∈ D)
    (hcD : c ∈ D) : Exp a D (ε / 4) := by
  intro X hX
  have mk : ∀ (g : G) {δ : G}, δ ∈ D → ((g * δ : G) : G ⧸ D) = g := fun g _ h => QuotientGroup.mk_mul_of_mem _ h
  have hK := closure_even ha2 hb2 hc2 hgen ha hb hc
  set Y := univ.filter fun g : G => χ g = 1 ∧ (g : G ⧸ D) ∈ X with hY
  have hYc : 2 * Y.card = X.card * Nat.card D := half hb hb2 hbD X
  have hKc : 2 * Nat.card (Subgroup.closure (gset (a * b) (a * c) : Set G)) = Nat.card (G ⧸ D) * Nat.card D := by
    have h1 := half hb hb2 hbD (univ : Finset (G ⧸ D))
    rw [card_univ, ← Nat.card_eq_fintype_card] at h1
    rw [← h1]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext g; simp [hK]
  have h1 := h Y (fun g hg => (hK g).2 (mem_filter.1 (mem_coe.1 hg)).2.1) (by
      have := Nat.mul_le_mul_right (Nat.card D) hX
      linarith)
  set E := univ.filter fun g : G => (g : G ⧸ D) ∈ X ∧ ((g * a : G) : G ⧸ D) ∉ X with hE
  have ib := inv_eq_of_mul_eq_one_left hb2
  have ic := inv_eq_of_mul_eq_one_left hc2
  have ia := inv_eq_of_mul_eq_one_left ha2
  have h2 : ((Y ×ˢ gset (a * b) (a * c)).filter fun y => y.1 * y.2 ∉ Y).card ≤ E.card * 4 := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (gset_card (a * b) (a * c)))
    rw [← card_product]
    let r : G → G := fun s => if s = a * b ∨ s = a * c then 1 else a * s⁻¹
    refine card_le_card_of_injOn (fun y => (y.1 * r y.2, y.2)) ?_ ?_
    · rintro ⟨y, s⟩ hy
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨h5, h6⟩ := mem_product.1 h3
      obtain ⟨-, h7, h8⟩ := mem_filter.1 h5
      have h9 : ((y * s : G) : G ⧸ D) ∉ X := fun h10 => h4 (mem_filter.2 ⟨mem_univ _, by
        have := (hK s).1 (Subgroup.subset_closure (mem_coe.2 h6))
        simp only [map_mul, h7, this, mul_one], h10⟩)
      refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, h6⟩)
      simp only
      by_cases h11 : s = a * b ∨ s = a * c
      · simp only [r, if_pos h11, mul_one]
        refine ⟨h8, ?_⟩
        rcases h11 with rfl | rfl
        · rwa [← mul_assoc, mk _ hbD] at h9
        · rwa [← mul_assoc, mk _ hcD] at h9
      · simp only [r, if_neg h11]
        push Not at h11
        simp only [gset, mem_insert, mem_singleton] at h6
        rcases h6 with rfl | rfl | rfl | rfl
        · exact absurd rfl h11.1
        · exact absurd rfl h11.2
        · have e : a * (a * b)⁻¹⁻¹ = b := by rw [inv_inv, ← mul_assoc, ha2, one_mul]
          rw [e, mk _ hbD]
          refine ⟨h8, ?_⟩
          rwa [mul_inv_rev, ia, ib, ← mul_assoc] at h9
        · have e : a * (a * c)⁻¹⁻¹ = c := by rw [inv_inv, ← mul_assoc, ha2, one_mul]
          rw [e, mk _ hcD]
          refine ⟨h8, ?_⟩
          rwa [mul_inv_rev, ia, ic, ← mul_assoc] at h9
    · rintro ⟨y, s⟩ _ ⟨y', s'⟩ _ h3
      simp only [Prod.mk.injEq] at h3
      obtain ⟨h4, rfl⟩ := h3
      rw [mul_right_cancel h4]
  have hD2 : 2 ≤ Nat.card D := by
    have : (Fintype.card (Fin 2)) ≤ Nat.card D := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective (fun i : Fin 2 => if i = 0 then (1 : D) else ⟨b, hbD⟩) ?_
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]
    simpa using this
  have h3 : X.card ≤ Y.card := by nlinarith
  have h4 : (X.card : ℝ) ≤ Y.card := by exact_mod_cast h3
  have h5 : (((Y ×ˢ gset (a * b) (a * c)).filter fun y => y.1 * y.2 ∉ Y).card : ℝ) ≤ E.card * 4 := by
    exact_mod_cast h2
  have h6 := mul_le_mul_of_nonneg_left h4 hε.le
  linarith

end SmallOrders
