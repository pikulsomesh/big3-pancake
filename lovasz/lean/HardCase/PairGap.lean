import HardCase.Ambient

/-! From expansion for a pair of generators of a subgroup of index at most 2 to expansion for the set
`tset` of the fast mixing theorem. -/

namespace HardCase

open Finset
open Classical Pointwise

/-- The pair `x, y` gives an `ε`-expander: `|AB| ≥ (1 + ε)|B|` for `A = {1, x, x⁻¹, y, y⁻¹}` and every set
`B` of at most half of the group. This is (1.1) of Becker and Breuillard. -/
def PairExpands {G : Type*} [Group G] (x y : G) (ε : ℝ) : Prop :=
  ∀ B : Finset G, 2 * B.card ≤ Nat.card G →
    (1 + ε) * B.card ≤ ((({1, x, x⁻¹, y, y⁻¹} : Finset G) * B).card : ℝ)

/-- the elements that leave `Z` under right multiplication by `g` -/
noncomputable def lv {Q : Type*} [Group Q] (Z : Finset Q) (g : Q) : ℕ := (Z.filter fun z => z * g ∉ Z).card

variable {G Q : Type*} [Group G] [Group Q]

lemma coset_expand [Finite G] (φ : G →* Q) (hφ : Function.Injective φ) {x y : G} {ε : ℝ}
    (h : PairExpands x y ε) (t : Q) (Z : Finset Q) (hZ : ∀ z ∈ Z, ∃ g, z = t * φ g)
    (h2 : 2 * Z.card ≤ Nat.card G) :
    ε * Z.card ≤ lv Z (φ x) + lv Z (φ x⁻¹) + lv Z (φ y) + lv Z (φ y⁻¹) := by
  have : Fintype G := Fintype.ofFinite G
  let f : G → Q := fun g => t * φ g⁻¹
  have hf : Function.Injective f := fun g g' e => inv_injective (hφ (mul_left_cancel e))
  set B : Finset G := univ.filter fun g => f g ∈ Z with hB
  have hBZ : B.image f = Z := by
    ext z
    simp only [hB, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hz
      obtain ⟨g, rfl⟩ := hZ z hz
      exact ⟨g⁻¹, by simpa [f] using hz, by simp [f]⟩
  have hc : B.card = Z.card := by rw [← hBZ, card_image_of_injective _ hf]
  have one : ∀ g : G, ((B.image fun b => g * b) \ B).card ≤ lv Z (φ g⁻¹) := by
    intro g
    refine card_le_card_of_injOn (fun u => f (g⁻¹ * u)) ?_ fun u _ u' _ e => mul_left_cancel (hf e)
    intro u hu
    obtain ⟨h3, h4⟩ := mem_sdiff.1 (mem_coe.1 hu)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 h3
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · have := (mem_filter.1 hb).2
      simpa using this
    · intro h5
      apply h4
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simpa [f, mul_assoc] using h5
  have hsub : ({1, x, x⁻¹, y, y⁻¹} : Finset G) * B ⊆ B ∪ (((B.image fun b => x⁻¹ * b) \ B) ∪
      ((B.image fun b => x * b) \ B) ∪ ((B.image fun b => y⁻¹ * b) \ B) ∪
      ((B.image fun b => y * b) \ B)) := by
    intro u hu
    obtain ⟨g, hg, b, hb, rfl⟩ := mem_mul.1 hu
    by_cases hc : g * b ∈ B
    · exact mem_union_left _ hc
    refine mem_union_right _ ?_
    simp only [mem_insert, mem_singleton] at hg
    simp only [mem_union, mem_sdiff, mem_image]
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simpa using hb) hc
    · exact Or.inl (Or.inl (Or.inr ⟨⟨b, hb, rfl⟩, hc⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨⟨b, hb, rfl⟩, hc⟩))
    · exact Or.inr ⟨⟨b, hb, rfl⟩, hc⟩
    · exact Or.inl (Or.inr ⟨⟨b, hb, rfl⟩, hc⟩)
  have h3 := h B (by rw [hc]; exact h2)
  have h4 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  have o1 := one x⁻¹
  have o2 := one x
  have o3 := one y⁻¹
  have o4 := one y
  rw [inv_inv] at o1 o3
  have h5 : (({1, x, x⁻¹, y, y⁻¹} : Finset G) * B).card ≤
      Z.card + (lv Z (φ x) + lv Z (φ x⁻¹) + lv Z (φ y) + lv Z (φ y⁻¹)) := by omega
  have h6 : (((({1, x, x⁻¹, y, y⁻¹} : Finset G) * B).card : ℕ) : ℝ) ≤
      Z.card + (lv Z (φ x) + lv Z (φ x⁻¹) + lv Z (φ y) + lv Z (φ y⁻¹)) := by exact_mod_cast h5
  rw [hc] at h3
  linarith

lemma expands_of_pair [Finite G] [Finite Q] (φ : G →* Q) (hφ : Function.Injective φ) {x y : G} {ε : ℝ} (hε : 0 < ε)
    (h : PairExpands x y ε) (hgen : Subgroup.closure {x, y} = ⊤)
    (hidx : ∀ u v : Q, u ∉ φ.range → v ∉ φ.range → u⁻¹ * v ∈ φ.range)
    {S : Finset Q} (hS : ∀ s ∈ S, s⁻¹ ∈ S) {s₁ s₂ s₃ : Q} (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (h3 : s₃ ∈ S)
    (hx : φ x = s₁⁻¹ * s₂) (hy : φ y = s₁⁻¹ * s₃) : CayExpands S (ε / (16 + ε)) := by
  intro X hX hc
  set H := Subgroup.closure (S : Set Q) with hH
  set K := φ.range with hK
  set d := ((X ×ˢ S).filter fun y => y.1 * y.2 ∉ X).card with hd
  have hSH : ∀ s ∈ S, s ∈ H := fun s hs => Subgroup.subset_closure hs
  have hKH : K ≤ H := by
    rw [hK, MonoidHom.range_eq_map, ← hgen, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · rw [hx]; exact H.mul_mem (H.inv_mem (hSH _ h1)) (hSH _ h2)
    · rw [hy]; exact H.mul_mem (H.inv_mem (hSH _ h1)) (hSH _ h3)
  have hKc : Nat.card K = Nat.card G := (Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv).symm
  -- one letter
  have l1 : ∀ s ∈ S, lv X s ≤ d := by
    intro s hs
    refine card_le_card_of_injOn (fun z => (z, s)) ?_ fun u _ u' _ e => (Prod.mk.inj e).1
    intro z hz
    obtain ⟨h4, h5⟩ := mem_filter.1 (mem_coe.1 hz)
    exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h4, hs⟩, h5⟩)
  -- two letters
  have l2 : ∀ s ∈ S, ∀ s' ∈ S, lv X (s * s') ≤ 2 * d := by
    intro s hs s' hs'
    have h4 : (X.filter fun z => z * (s * s') ∉ X) ⊆ (X.filter fun z => z * s ∉ X) ∪
        ((X.filter fun z => z * s' ∉ X).image fun z => z * s⁻¹) := by
      intro z hz
      obtain ⟨h5, h6⟩ := mem_filter.1 hz
      by_cases h7 : z * s ∈ X
      · refine mem_union_right _ (mem_image.2 ⟨z * s, mem_filter.2 ⟨h7, by rwa [mul_assoc]⟩, by simp⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨h5, h7⟩)
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    have h6 : ((X.filter fun z => z * s' ∉ X).image fun z => z * s⁻¹).card ≤ lv X s' := card_image_le
    have h7 := l1 s hs
    have h8 := l1 s' hs'
    unfold lv at *
    omega
  -- a part of `X` in one coset
  have part : ∀ Z : Finset Q, Z ⊆ X → (∀ z ∈ Z, ∀ k ∈ K, z * k ∈ X → z * k ∈ Z) → ∀ t : Q,
      (∀ z ∈ Z, ∃ g, z = t * φ g) → 2 * Z.card ≤ Nat.card G → ε * Z.card ≤ 8 * d := by
    intro Z hZX hZ t ht hZc
    have m : ∀ g : G, lv Z (φ g) ≤ lv X (φ g) := by
      intro g
      refine card_le_card fun z hz => ?_
      obtain ⟨h5, h6⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hZX h5, fun h7 => h6 (hZ z h5 _ ⟨g, rfl⟩ h7)⟩
    have e1 : lv X (φ x) ≤ 2 * d := by rw [hx]; exact l2 _ (hS _ h1) _ h2
    have e2 : lv X (φ x⁻¹) ≤ 2 * d := by
      rw [map_inv, hx, mul_inv_rev, inv_inv]; exact l2 _ (hS _ h2) _ h1
    have e3 : lv X (φ y) ≤ 2 * d := by rw [hy]; exact l2 _ (hS _ h1) _ h3
    have e4 : lv X (φ y⁻¹) ≤ 2 * d := by
      rw [map_inv, hy, mul_inv_rev, inv_inv]; exact l2 _ (hS _ h3) _ h1
    have h5 := coset_expand φ hφ h t Z ht hZc
    have h6 : lv Z (φ x) + lv Z (φ x⁻¹) + lv Z (φ y) + lv Z (φ y⁻¹) ≤ 8 * d := by
      have := m x; have := m x⁻¹; have := m y; have := m y⁻¹; omega
    have h7 : ((lv Z (φ x) + lv Z (φ x⁻¹) + lv Z (φ y) + lv Z (φ y⁻¹) : ℕ) : ℝ) ≤ ((8 * d : ℕ) : ℝ) :=
      Nat.cast_le.2 h6
    push_cast at h7
    linarith
  have fin : ε * X.card ≤ (16 + ε) * d → ε / (16 + ε) * X.card ≤ d := by
    intro h5
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  by_cases hSK : ∀ s ∈ S, s ∈ K
  · have hHK : H = K := le_antisymm ((Subgroup.closure_le _).2 hSK) hKH
    apply fin
    have := part X subset_rfl (fun z _ k _ h => h) 1 (fun z hz => by
      have h5 : z ∈ K := hHK ▸ hX hz
      obtain ⟨g, rfl⟩ := h5
      exact ⟨g, by simp⟩) (by rw [← hKc, ← hHK]; exact hc)
    nlinarith
  · push Not at hSK
    obtain ⟨s, hs, hsK⟩ := hSK
    have hKt : ∀ u, u ∉ K → u⁻¹ ∉ K := fun u hu h => hu (by simpa using K.inv_mem h)
    have hcH : Nat.card H ≤ 2 * Nat.card G := by
      have h5 : (H : Set Q) ⊆ (K : Set Q) ∪ (fun k => s * k) '' (K : Set Q) := by
        intro u _
        by_cases hu : u ∈ K
        · exact Or.inl hu
        · exact Or.inr ⟨s⁻¹ * u, hidx _ _ hsK hu, by simp⟩
      have h6 := (Set.ncard_le_ncard h5 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h7 := Set.ncard_image_le (f := fun k => s * k) (Set.toFinite (K : Set Q))
      have h8 : (K : Set Q).ncard = Nat.card K := rfl
      have h9 : (H : Set Q).ncard = Nat.card H := rfl
      omega
    set X₁ := X.filter fun z => z ∈ K with hX₁
    set X₂ := X.filter fun z => z ∉ K with hX₂
    have hsum : X₁.card + X₂.card = X.card := card_filter_add_card_filter_not _
    have p1 : 2 * X₁.card ≤ Nat.card G → ε * X₁.card ≤ 8 * d := part X₁ (filter_subset _ _)
      (fun z hz k hk h5 => mem_filter.2 ⟨h5, K.mul_mem (mem_filter.1 hz).2 hk⟩) 1
      (fun z hz => by
        obtain ⟨g, rfl⟩ := (mem_filter.1 hz).2
        exact ⟨g, by simp⟩)
    have p2 : 2 * X₂.card ≤ Nat.card G → ε * X₂.card ≤ 8 * d := part X₂ (filter_subset _ _)
      (fun z hz k hk h5 => mem_filter.2 ⟨h5, fun h6 => (mem_filter.1 hz).2
        (by simpa using K.mul_mem h6 (K.inv_mem hk))⟩) s
      (fun z hz => by
        obtain ⟨g, hg⟩ := hidx _ _ hsK (mem_filter.1 hz).2
        exact ⟨g, by rw [hg]; simp⟩)
    have q1 : X₁.card ≤ X₂.card + d := by
      have h5 : X₁ ⊆ (X.filter fun z => z * s ∉ X) ∪ X₂.image fun z => z * s⁻¹ := by
        intro z hz
        obtain ⟨h6, h7⟩ := mem_filter.1 hz
        by_cases h8 : z * s ∈ X
        · refine mem_union_right _ (mem_image.2 ⟨z * s, mem_filter.2 ⟨h8, fun h9 => hsK ?_⟩, by simp⟩)
          simpa using K.mul_mem (K.inv_mem h7) h9
        · exact mem_union_left _ (mem_filter.2 ⟨h6, h8⟩)
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      have h7 : (X₂.image fun z => z * s⁻¹).card ≤ X₂.card := card_image_le
      have h8 := l1 s hs
      unfold lv at h8
      omega
    have q2 : X₂.card ≤ X₁.card + d := by
      have h5 : X₂ ⊆ (X.filter fun z => z * s ∉ X) ∪ X₁.image fun z => z * s⁻¹ := by
        intro z hz
        obtain ⟨h6, h7⟩ := mem_filter.1 hz
        by_cases h8 : z * s ∈ X
        · refine mem_union_right _ (mem_image.2 ⟨z * s, mem_filter.2 ⟨h8, ?_⟩, by simp⟩)
          simpa using hidx _ _ (hKt _ h7) hsK
        · exact mem_union_left _ (mem_filter.2 ⟨h6, h8⟩)
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      have h7 : (X₁.image fun z => z * s⁻¹).card ≤ X₁.card := card_image_le
      have h8 := l1 s hs
      unfold lv at h8
      omega
    apply fin
    have hsum' : (X₁.card : ℝ) + X₂.card = X.card := by exact_mod_cast hsum
    have q1' : (X₁.card : ℝ) ≤ X₂.card + d := by exact_mod_cast q1
    have q2' : (X₂.card : ℝ) ≤ X₁.card + d := by exact_mod_cast q2
    rcases le_total X₁.card X₂.card with h5 | h5
    · have := p1 (by omega)
      rw [← hsum']; nlinarith
    · have := p2 (by omega)
      rw [← hsum']; nlinarith

end HardCase
