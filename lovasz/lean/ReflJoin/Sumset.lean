import ReflMap.Inst

/-! The products of two elements of a symmetric set in a group of odd order. -/

namespace ReflJoin

open Finset
open Classical

variable {Z : Type*} [Group Z] [Fintype Z]

/-- the products of two elements -/
noncomputable def SS (S : Finset Z) : Finset Z := image₂ (· * ·) S S

omit [Fintype Z] in
lemma mem_SS {S : Finset Z} {d : Z} : d ∈ SS S ↔ ∃ t ∈ S, ∃ u ∈ S, t * u = d := mem_image₂

/-- **Products.** If no product of two elements is in `S`, there are at least `3|S|/2` products. -/
lemma card_SS {S : Finset Z} (hi : ∀ s ∈ S, s⁻¹ ∈ S) (ho : Odd (Fintype.card Z)) (hne : S.Nonempty)
    (hd : ∀ s ∈ S, s ∉ SS S) : 3 * S.card ≤ 2 * (SS S).card := by
  by_contra hcon
  have f : ∀ d ∈ SS S, S.card < 2 * (S.filter fun x => d⁻¹ * x ∈ S).card := by
    intro d h
    obtain ⟨t, ht, u, hu, rfl⟩ := mem_SS.1 h
    have e1 := card_union_add_card_inter (S.image (u * ·)) (S.image (t⁻¹ * ·))
    rw [card_image_of_injective _ (mul_right_injective u), card_image_of_injective _ (mul_right_injective t⁻¹)] at e1
    have e2 : (S.image (u * ·) ∪ S.image (t⁻¹ * ·)).card ≤ (SS S).card := by
      refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_) <;>
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exacts [mem_SS.2 ⟨u, hu, y, hy, rfl⟩, mem_SS.2 ⟨_, hi t ht, y, hy, rfl⟩]
    have e3 : (S.image (u * ·) ∩ S.image (t⁻¹ * ·)).card ≤ (S.filter fun x => (t * u)⁻¹ * x ∈ S).card := by
      refine card_le_card_of_injOn (t * ·) (fun x hx => ?_) (mul_right_injective t).injOn
      obtain ⟨h1, h2⟩ := mem_inter.1 (mem_coe.1 hx)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
      obtain ⟨z, hz, h3⟩ := mem_image.1 h2
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · change t * (u * y) ∈ S
        rw [← show t⁻¹ * z = u * y from h3, mul_inv_cancel_left]; exact hz
      · change (t * u)⁻¹ * (t * (u * y)) ∈ S
        rw [← mul_assoc t, inv_mul_cancel_left]; exact hy
    omega
  have inv : ∀ d ∈ SS S, d⁻¹ ∈ SS S := by
    intro d h
    obtain ⟨t, ht, u, hu, rfl⟩ := mem_SS.1 h
    exact mem_SS.2 ⟨_, hi u hu, _, hi t ht, (mul_inv_rev _ _).symm⟩
  have cl : ∀ d ∈ SS S, ∀ d' ∈ SS S, d' * d ∈ SS S := by
    intro d h d' h'
    have h1 := f d h
    have h2 := f _ (inv d' h')
    have h3 := card_union_add_card_inter (S.filter fun x => d⁻¹ * x ∈ S) (S.filter fun x => d'⁻¹⁻¹ * x ∈ S)
    have h4 : ((S.filter fun x => d⁻¹ * x ∈ S) ∪ S.filter fun x => d'⁻¹⁻¹ * x ∈ S).card ≤ S.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < ((S.filter fun x => d⁻¹ * x ∈ S) ∩
      S.filter fun x => d'⁻¹⁻¹ * x ∈ S).card by omega)
    obtain ⟨h5, h6⟩ := mem_inter.1 hx
    have h5 := (mem_filter.1 h5).2
    have h6 := (mem_filter.1 h6).2
    rw [inv_inv] at h6
    exact mem_SS.2 ⟨_, h6, _, hi _ h5, by group⟩
  obtain ⟨s, hs⟩ := hne
  have pw : ∀ k : ℕ, (s * s) ^ (k + 1) ∈ SS S := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]; exact mem_SS.2 ⟨s, hs, s, hs, rfl⟩
    | succ k ih => rw [pow_succ]; exact cl _ (mem_SS.2 ⟨s, hs, s, hs, rfl⟩) _ ih
  obtain ⟨h, hh⟩ := ho
  refine hd s hs ?_
  have h1 := pw h
  rwa [← pow_two, ← pow_mul, show 2 * (h + 1) = Fintype.card Z + 1 by omega, pow_succ, pow_card_eq_one,
    one_mul] at h1

end ReflJoin
