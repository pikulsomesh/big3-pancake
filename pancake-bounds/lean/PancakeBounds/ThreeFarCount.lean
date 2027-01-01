import PancakeBounds.ThreeFar6
import PancakeBounds.ThreeCount

/-!
# The counting part, far half: the counts

`far_count`: in rigid surroundings nearly all letters have no far neighbours.
-/

namespace Pancake.Three
open Finset Classical
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {J : ℤ → ℤ} {Φ : ℤ → ZMod 3 → ZMod 3}

theorem Ball.left : ∀ {k : ℕ} {x y : ℤ}, Ball p (k + 1) x y → ∃ z, (z = x ∨ Step p x z) ∧ Ball p k z y
  | 0, x, y, ⟨z, h1, h2⟩ => by
    cases h1
    exact ⟨y, h2.imp Eq.symm id, rfl⟩
  | k + 1, x, y, ⟨z, h1, h2⟩ => by
    obtain ⟨w, h3, h4⟩ := Ball.left h1
    exact ⟨w, h3, z, h4, h2⟩

theorem nb_count (X : Finset ℤ) (hV : ∀ x y, V x → Step p x y → y ∈ X) (k : ℕ) :
    #{x ∈ X | ¬ Nb p V k x} ≤ 6 ^ k * #{x ∈ X | ¬ V x} := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    refine card_le_card fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h1, fun h3 => h2 fun y hy => by cases hy; exact h3⟩
  | succ k ih =>
    have h := card_four {x ∈ X | ¬ Nb p V (k + 1) x} {x ∈ X | ¬ Nb p V k x} ({x ∈ X | ¬ V x} ∪ {x ∈ X | ¬ Nb p V k x}) (· - 1) (· + 1) p.symm p (by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      simp only [Nb, not_forall] at h2
      obtain ⟨y, h3, h4⟩ := h2
      obtain ⟨z, h5, h6⟩ := h3.left
      have h7 : ¬ Nb p V k z := fun h => h4 (h y h6)
      by_cases h8 : V x
      · rcases h5 with rfl | h5
        · simp only [mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.2 ⟨h1, h7⟩)))))
        · have h9 : z ∈ ({x ∈ X | ¬ Nb p V k x} : Finset ℤ) := mem_filter.2 ⟨hV x z h8 h5, h7⟩
          simp only [mem_union, mem_image]
          rcases h5 with h5 | h5 | h5 | h5
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, h9, by omega⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨z, h9, by omega⟩))
          · exact Or.inl (Or.inr ⟨z, h9, by simp [h5]⟩)
          · exact Or.inr ⟨z, h9, h5⟩
      · simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.2 ⟨h1, h8⟩))))))
    have h0 := card_union_le {x ∈ X | ¬ V x} {x ∈ X | ¬ Nb p V k x}
    have h1 : 6 ^ (k + 1) * #{x ∈ X | ¬ V x} = 6 * (6 ^ k * #{x ∈ X | ¬ V x}) := by ring
    have h2 : #{x ∈ X | ¬ V x} ≤ 6 ^ k * #{x ∈ X | ¬ V x} := Nat.le_mul_of_pos_left _ (by positivity)
    omega

theorem Ctx.mono {V' : ℤ → Prop} (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (h : ∀ x, V' x → V x) : Ctx n H p top Gd Gd₂ Dp V' J Φ :=
  ⟨hC.rules, fun x hx => hC.clean x (h x hx), fun x hx => hC.far x (h x hx), fun x y hx hy => hC.same x y (h x hx) (h y hy),
    fun x hx => hC.inj x (h x hx), fun x hx => hC.two x (h x hx), fun x hx => hC.bad x (h x hx)⟩

/-- the parent of the interior arrow that starts at `s`, and whether it is the second child -/
noncomputable def dec (H : ℤ) (p : Equiv.Perm ℤ) (s : ℤ) : ℤ × Bool :=
  let e : ℤ := if Nr H p s (-1) then 1 else -1
  if Nr H p (p.symm (s - e)) e then (p.symm (s - e), false)
  else if Nr H p (p.symm (s - e)) (-e) then (p.symm (p.symm (s - e) - e), true)
  else (p.symm (p.symm (s - 2 * e) - e), true)

theorem Nr.uniq {x e e' : ℤ} (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (h : Nr H p x e) (h' : Nr H p x e') : e = e' := by
  have h1 := h.2.1
  have h2 := h'.2.1
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega

theorem dec_e {s e : ℤ} (he : e = 1 ∨ e = -1) (h : Nr H p s (-e)) : (if Nr H p s (-1) then 1 else -1 : ℤ) = e := by
  rcases he with rfl | rfl
  · rw [ite_eq_left h]
  · rw [ite_eq_right]
    intro h'
    have := Nr.uniq (Or.inr rfl) (Or.inl (by ring)) h' h
    omega

/-- an interior arrow starts at `x` -/
def Int4 (H : ℤ) (p : Equiv.Perm ℤ) (x : ℤ) : Prop := ∃ e, (e = 1 ∨ e = -1) ∧ In4 H p x e

theorem children (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {m : ℤ} (hm : Nb p V 12 m) (h : Int4 H p m) :
    (∃ s, V s ∧ Int4 H p s ∧ dec H p s = (m, false)) ∧ ∃ s, V s ∧ Int4 H p s ∧ dec H p s = (m, true) := by
  obtain ⟨e, he, h⟩ := h
  have he' : -e = 1 ∨ -e = -1 := by omega
  obtain ⟨h1, h2⟩ := step4 hC hH hm he h
  have hr : Nb p V 10 (p m + e) := (hm.go (stepP p m)).go (Ball.near _ he)
  have hq' : Nb p V 9 (p (p m + e)) := hr.go (stepP p _)
  have hr' : Nb p V 8 (p (p m + e) + e) := hq'.go (Ball.near _ he)
  have hf' : Nb p V 7 (p (p m + e) + 2 * e) := by
    have := hr'.go (Ball.near _ he); rwa [add_assoc, ← two_mul] at this
  have n1 : ¬ Nr H p (p m + e) e := fun h3 => by
    have := Nr.uniq he he' h3 h1.1; omega
  refine ⟨⟨_, hr.self, ⟨-e, he', h1⟩, ?_⟩, ?_⟩
  · simp only [dec, dec_e he h1.1, add_sub_cancel_right, Equiv.symm_apply_apply]
    rw [ite_eq_left h.1]
  · rcases h2 with h2 | ⟨h2, w, hw, hwi⟩
    · refine ⟨_, hr'.self, ⟨-e, he', h2⟩, ?_⟩
      simp only [dec, dec_e he h2.1, add_sub_cancel_right, Equiv.symm_apply_apply]
      rw [ite_eq_right n1, ite_eq_left h1.1]
    · refine ⟨_, hf'.self, ⟨-e, he', h2⟩, ?_⟩
      have e1 : p (p m + e) + 2 * e - e = p w := by rw [hw]; ring
      have hi : p w / H = m / H := by
        rw [hw]
        have := h.2.1
        exact (hC.nb hH hq'.self (by omega) (by omega)).trans this
      have n2 : ∀ d, ¬ Nr H p w d := fun d h3 => hwi (by rw [← h3.1, hi])
      simp only [dec, dec_e he h2.1, add_sub_cancel_right, Equiv.symm_apply_apply, e1]
      rw [ite_eq_right (n2 _), ite_eq_right (n2 _)]

/-- **Step 4, the count**: few interior arrows -/
theorem int_count (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) (X : Finset ℤ) (hV : ∀ x y, V x → Step p x y → y ∈ X) (hV0 : ∀ x, V x → x ∈ X) :
    #{x ∈ X | V x ∧ Int4 H p x} ≤ 2 * (6 ^ 12 * #{x ∈ X | ¬ V x}) := by
  have h1 := nb_count X hV 12
  set I : Finset ℤ := {x ∈ X | V x ∧ Int4 H p x}
  set N : Finset ℤ := {x ∈ X | Nb p V 12 x ∧ Int4 H p x}
  have h2 : #I ≤ #N + #{x ∈ X | ¬ Nb p V 12 x} := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    simp only [I, N, mem_filter, mem_union] at *
    tauto
  have h3 : N ×ˢ (univ : Finset Bool) ⊆ I.image (dec H p) := by
    rintro ⟨m, b⟩ hm
    have hm := (mem_filter.1 (mem_product.1 hm).1).2
    obtain ⟨⟨s, a1, a2, a3⟩, ⟨s', b1, b2, b3⟩⟩ := children hC hH hm.1 hm.2
    cases b
    · exact mem_image.2 ⟨s, mem_filter.2 ⟨hV0 s a1, a1, a2⟩, a3⟩
    · exact mem_image.2 ⟨s', mem_filter.2 ⟨hV0 s' b1, b1, b2⟩, b3⟩
  have h4 := (card_le_card h3).trans card_image_le
  rw [card_product, card_univ, Fintype.card_bool] at h4
  omega

/-- **Steps 4 to 6, the count**: nearly all letters have no far neighbours. -/
theorem far_count (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) (X : Finset ℤ) (hV : ∀ x y, V x → Step p x y → y ∈ X) (hV0 : ∀ x, V x → x ∈ X) :
    ∃ V' : ℤ → Prop, (∀ x, V' x → V x) ∧ (∀ x y, V' x → Step p x y → y / H = x / H) ∧
      #{x ∈ X | ¬ V' x} ≤ 6 ^ 1 * (6 ^ 14 * ((1 + 2 * 6 ^ 12) * #{x ∈ X | ¬ V x})) := by
  let V₁ : ℤ → Prop := fun x => V x ∧ ¬ Int4 H p x
  have h1 := int_count hC hH X hV hV0
  have hC1 : Ctx n H p top Gd Gd₂ Dp V₁ J Φ := hC.mono fun x h => h.1
  have b1 : #{x ∈ X | ¬ V₁ x} ≤ (1 + 2 * 6 ^ 12) * #{x ∈ X | ¬ V x} := by
    have h3 := split_bad X V (fun x => ¬ Int4 H p x)
    simp only [not_not] at h3
    change #{x ∈ X | ¬ (V x ∧ _)} ≤ _
    simp only [ncnt] at *
    omega
  have hV1 : ∀ x y, V₁ x → Step p x y → y ∈ X := fun x y h => hV x y h.1
  have b2 := nb_count X hV1 14
  have hV2 : ∀ x y, Nb p V₁ 14 x → Step p x y → y ∈ X := fun x y h => hV1 x y h.self
  have b3 := nb_count X hV2 1
  have near : ∀ x, Nb p V₁ 14 x → p x / H = x / H := fun x hx => by
    rcases step1 hC1 hH (hx.le (k := 1) (by omega)) with ⟨e, -, h, -⟩ | h
    · exact h
    · exact absurd h (no_far hC1 hH (fun x e h he h' => h.2 ⟨e, he, h'⟩) hx)
  refine ⟨Nb p (Nb p V₁ 14) 1, fun x h => h.self.self.1, ?_, ?_⟩
  · intro x y hx hs
    rcases id hs with h | h | h | h
    · rw [h]; exact hC.nb hH hx.self.self.1 (by omega) (by omega)
    · rw [h]; exact hC.nb hH hx.self.self.1 (d := -1) (by omega) (by omega)
    · rw [h]; exact near x hx.self
    · rw [← h]; exact (near y (hx.go (k := 0) hs).self).symm
  · exact b3.trans (Nat.mul_le_mul_left _ (b2.trans (Nat.mul_le_mul_left _ ((le_of_eq (by congr)).trans b1))))
end
end Pancake.Three
