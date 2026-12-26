import NoShort.LoopQuot
import Mathlib.Data.Set.Finite.List

/-! **Theorem R** of `lovasz/NO_SHORT_RELATIONS.md`, with an explicit bound. -/

open Finset
open Classical

namespace NoShort

universe u

/-! ### Sets with few crossing triples -/

section Cross
variable {G : Type u} [Group G] [Fintype G] {A B C : G} {D : Subgroup G}

/-- The flags of the triples that meet `S` and the rest of the points outside `Z`. -/
noncomputable def fl (A B : G) (D : Subgroup G) (Z S : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => (∃ p ∈ HardCase.tri A B D g, p ∈ S) ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∧ p ∉ Z

lemma mem_fl {Z S : Finset (G ⧸ D)} {g : G} : g ∈ fl A B D Z S ↔
    (∃ p ∈ HardCase.tri A B D g, p ∈ S) ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∧ p ∉ Z := by
  simp [fl]

lemma mem_tri' (x g : G) (p : G ⧸ D) : p ∈ HardCase.tri A B D (x * g) ↔ x⁻¹ • p ∈ HardCase.tri A B D g := by
  rw [← HardCase.Pts.mem_tri_smul x g, smul_inv_smul]

lemma mem_img (x : G) (S : Finset (G ⧸ D)) (p : G ⧸ D) : p ∈ S.image (fun q => x • q) ↔ x⁻¹ • p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_image.1 h
    rwa [inv_smul_smul]
  · intro h
    exact mem_image.2 ⟨_, h, smul_inv_smul x p⟩

lemma fl_smul (x : G) {Z : Finset (G ⧸ D)} (hZ : ∀ p, x • p ∈ Z ↔ p ∈ Z) (S : Finset (G ⧸ D)) (g : G) :
    x * g ∈ fl A B D Z (S.image fun q => x • q) ↔ g ∈ fl A B D Z S := by
  have key : ∀ P : G ⧸ D → Prop, (∃ p ∈ HardCase.tri A B D (x * g), P p) ↔
      ∃ p ∈ HardCase.tri A B D g, P (x • p) := by
    intro P
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨x⁻¹ • p, (mem_tri' _ _ _).1 hp, by rwa [smul_inv_smul]⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨x • p, (HardCase.Pts.mem_tri_smul _ _ _).2 hp, h⟩
  rw [mem_fl, mem_fl, key, key]
  simp only [mem_img, inv_smul_smul, hZ]

lemma fl_smul_card (x : G) {Z : Finset (G ⧸ D)} (hZ : ∀ p, x • p ∈ Z ↔ p ∈ Z) (S : Finset (G ⧸ D)) :
    (fl A B D Z (S.image fun q => x • q)).card = (fl A B D Z S).card := by
  symm
  refine card_bij (fun g _ => x * g) (fun g hg => (fl_smul x hZ S g).2 hg)
    (fun _ _ _ _ h => mul_left_cancel h) (fun g hg => ⟨x⁻¹ * g, ?_, by simp⟩)
  rw [← fl_smul x hZ, mul_inv_cancel_left]; exact hg

lemma ite_submod {p q r s : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} {_ : Decidable s} (h1 : p → r ∨ s) (h2 : q → r ∨ s) (h3 : p → q → r ∧ s) :
    (if p then 1 else 0) + (if q then 1 else 0) ≤ (if r then 1 else 0) + (if s then 1 else (0 : ℕ)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;> simp_all

/-- Submodularity. -/
lemma fl_submod (Z S S' : Finset (G ⧸ D)) :
    (fl A B D Z (S ∩ S')).card + (fl A B D Z (S ∪ S')).card ≤ (fl A B D Z S).card + (fl A B D Z S').card := by
  simp only [fl, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have h1 : ((∃ p ∈ HardCase.tri A B D g, p ∈ S ∩ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∩ S' ∧ p ∉ Z) →
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S) ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∧ p ∉ Z) ∨
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S' ∧ p ∉ Z) := by
    rintro ⟨⟨p, hp, hpS⟩, q, hq, hqS, hqZ⟩
    rw [mem_inter] at hpS hqS
    by_cases h : q ∈ S
    · exact Or.inr ⟨⟨p, hp, hpS.2⟩, q, hq, fun h' => hqS ⟨h, h'⟩, hqZ⟩
    · exact Or.inl ⟨⟨p, hp, hpS.1⟩, q, hq, h, hqZ⟩
  have h2 : ((∃ p ∈ HardCase.tri A B D g, p ∈ S ∪ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∪ S' ∧ p ∉ Z) →
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S) ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∧ p ∉ Z) ∨
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S' ∧ p ∉ Z) := by
    rintro ⟨⟨p, hp, hpS⟩, q, hq, hqS, hqZ⟩
    rw [mem_union, not_or] at hqS
    rcases mem_union.1 hpS with h | h
    · exact Or.inl ⟨⟨p, hp, h⟩, q, hq, hqS.1, hqZ⟩
    · exact Or.inr ⟨⟨p, hp, h⟩, q, hq, hqS.2, hqZ⟩
  have h3 : ((∃ p ∈ HardCase.tri A B D g, p ∈ S ∩ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∩ S' ∧ p ∉ Z) →
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S ∪ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∪ S' ∧ p ∉ Z) →
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S) ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S ∧ p ∉ Z) ∧
      ((∃ p ∈ HardCase.tri A B D g, p ∈ S') ∧ ∃ p ∈ HardCase.tri A B D g, p ∉ S' ∧ p ∉ Z) := by
    rintro ⟨⟨p, hp, hpS⟩, -⟩ ⟨-, q, hq, hqS, hqZ⟩
    rw [mem_inter] at hpS
    rw [mem_union, not_or] at hqS
    exact ⟨⟨⟨p, hp, hpS.1⟩, q, hq, hqS.1, hqZ⟩, ⟨p, hp, hpS.2⟩, q, hq, hqS.2, hqZ⟩
  exact ite_submod h1 h2 h3

/-- A difference with a set that no triple leaves. -/
lemma fl_sdiff {Z S P : Finset (G ⧸ D)} (hP : fl A B D Z P = ∅) (hPZ : Disjoint P Z) (hS : P ⊆ S) (hSZ : Disjoint S Z) :
    fl A B D Z (S \ P) = fl A B D Z S := by
  have h0 : ∀ g, (∃ p ∈ HardCase.tri A B D g, p ∈ P) → ∀ p ∈ HardCase.tri A B D g, p ∉ Z → p ∈ P := by
    intro g h1 p hp hpZ
    by_contra h2
    have : g ∈ fl A B D Z P := mem_fl.2 ⟨h1, p, hp, h2, hpZ⟩
    rw [hP] at this; exact notMem_empty _ this
  ext g
  rw [mem_fl, mem_fl]
  constructor
  · rintro ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩
    rw [mem_sdiff] at h1
    refine ⟨⟨p, hp, h1.1⟩, q, hq, fun h4 => ?_, h3⟩
    have h5 : q ∈ P := by by_contra h5; exact h2 (mem_sdiff.2 ⟨h4, h5⟩)
    exact h1.2 (h0 g ⟨q, hq, h5⟩ p hp (disjoint_left.1 hSZ h1.1))
  · rintro ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩
    refine ⟨⟨p, hp, mem_sdiff.2 ⟨h1, fun h4 => h2 (hS (h0 g ⟨p, hp, h4⟩ q hq h3))⟩⟩, q, hq,
      fun h4 => h2 (mem_sdiff.1 h4).1, h3⟩

lemma fl_sdiff' {Z S Q : Finset (G ⧸ D)} (hQ : fl A B D Z Q = ∅) (hQZ : Disjoint Q Z) (hS : S ⊆ Q) :
    fl A B D Z (Q \ S) = fl A B D Z S := by
  have h0 : ∀ g, (∃ p ∈ HardCase.tri A B D g, p ∈ Q) → ∀ p ∈ HardCase.tri A B D g, p ∉ Z → p ∈ Q := by
    intro g h1 p hp hpZ
    by_contra h2
    have : g ∈ fl A B D Z Q := mem_fl.2 ⟨h1, p, hp, h2, hpZ⟩
    rw [hQ] at this; exact notMem_empty _ this
  ext g
  rw [mem_fl, mem_fl]
  constructor
  · rintro ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩
    rw [mem_sdiff] at h1
    have h4 := h0 g ⟨p, hp, h1.1⟩ q hq h3
    have h5 : q ∈ S := by by_contra h5; exact h2 (mem_sdiff.2 ⟨h4, h5⟩)
    exact ⟨⟨q, hq, h5⟩, p, hp, h1.2, disjoint_left.1 hQZ h1.1⟩
  · rintro ⟨⟨p, hp, h1⟩, q, hq, h2, h3⟩
    exact ⟨⟨q, hq, mem_sdiff.2 ⟨h0 g ⟨p, hp, hS h1⟩ q hq h3, h2⟩⟩, p, hp,
      fun h4 => (mem_sdiff.1 h4).2 h1, disjoint_left.1 hQZ (hS h1)⟩

lemma fl_all (Z : Finset (G ⧸ D)) : fl A B D Z Zᶜ = ∅ := by
  ext g; rw [mem_fl]; simp

variable (H : HardCase.Pts A B C D)
include H

/-- **Sets with few crossing triples.** `T` is a group that maps `Z` to itself, `|Z| ≤ 2|T|`. If
sets of fewer than `k` points outside `Z` have enough crossing triples, and the cut of larger sets
is large, then every set has enough crossing triples, unless it has none. -/
theorem few_crossing (T : Subgroup G) (Z : Finset (G ⧸ D)) (hT : ∀ x ∈ T, ∀ p, x • p ∈ Z ↔ p ∈ Z)
    (hZT : Z.card ≤ 2 * Nat.card T) (k : ℕ)
    (small : ∀ S : Finset (G ⧸ D), Disjoint S Z → S.Nonempty → S.card < k →
      3 * Nat.card D ≤ (fl A B D Z S).card)
    (large : ∀ S : Finset (G ⧸ D), k ≤ S.card → k ≤ Sᶜ.card →
      3 * Nat.card D + 54 * Nat.card D ^ 2 < HardCase.Pts.cr A B D S)
    (S : Finset (G ⧸ D)) (hS : Disjoint S Z) (h1 : (fl A B D Z S).Nonempty) :
    3 * Nat.card D ≤ (fl A B D Z S).card := by
  by_contra hlt
  push Not at hlt
  -- a set with the fewest crossing triples, and the smallest among these
  let 𝓑 : Finset (Finset (G ⧸ D)) := univ.filter fun S => Disjoint S Z ∧ (fl A B D Z S).Nonempty
  have hne : 𝓑.Nonempty := ⟨S, mem_filter.2 ⟨mem_univ _, hS, h1⟩⟩
  obtain ⟨S₀, hS₀, hmin₀⟩ := exists_min_image 𝓑 (fun S => (fl A B D Z S).card) hne
  let 𝓒 := 𝓑.filter fun S => (fl A B D Z S).card = (fl A B D Z S₀).card
  obtain ⟨R, hR, hminR⟩ := exists_min_image 𝓒 card ⟨S₀, mem_filter.2 ⟨hS₀, rfl⟩⟩
  obtain ⟨hR1, hR2⟩ := mem_filter.1 hR
  obtain ⟨-, hRZ, hRF⟩ := mem_filter.1 hR1
  have m1 : ∀ P, Disjoint P Z → (fl A B D Z P).Nonempty → (fl A B D Z R).card ≤ (fl A B D Z P).card :=
    fun P h h' => hR2 ▸ hmin₀ P (mem_filter.2 ⟨mem_univ _, h, h'⟩)
  have m2 : ∀ P, Disjoint P Z → (fl A B D Z P).card = (fl A B D Z R).card → R.card ≤ P.card :=
    fun P h h' => hminR P (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h, card_pos.1 (h' ▸ card_pos.2 hRF)⟩,
      h'.trans hR2⟩)
  have hF : (fl A B D Z R).card < 3 * Nat.card D :=
    (m1 S hS h1).trans_lt hlt
  have hRne : R.Nonempty := by
    obtain ⟨g, hg⟩ := hRF
    obtain ⟨⟨p, -, hp⟩, -⟩ := mem_fl.1 hg
    exact ⟨p, hp⟩
  -- translates are equal or disjoint
  have hdis : ∀ x ∈ T, ¬ Disjoint (R.image fun q => x • q) R → (R.image fun q => x • q) = R := by
    intro x hx hnd
    set R' := R.image fun q => x • q with hR'
    have hR'Z : Disjoint R' Z := by
      rw [disjoint_left]; intro p hp hpZ
      rw [mem_img] at hp
      refine disjoint_left.1 hRZ hp ?_
      rw [← hT x hx, smul_inv_smul]; exact hpZ
    have hF' : (fl A B D Z R').card = (fl A B D Z R).card := fl_smul_card x (hT x hx) R
    have hc' : R'.card = R.card := card_image_of_injective _ (MulAction.injective x)
    by_contra hne'
    have hi : (R' ∩ R).Nonempty := not_disjoint_iff_nonempty_inter.1 hnd
    have hlt' : (R' ∩ R).card < R.card := by
      refine card_lt_card ⟨inter_subset_right, fun h => hne' ?_⟩
      exact (eq_of_subset_of_card_le (fun p hp => (mem_inter.1 (h hp)).1) hc'.le).symm
    have hiZ : Disjoint (R' ∩ R) Z := disjoint_of_subset_left inter_subset_right hRZ
    rcases (fl A B D Z (R' ∩ R)).eq_empty_or_nonempty with h0 | h0
    · have h2 := fl_sdiff h0 hiZ inter_subset_right hRZ
      have h3 := m2 _ (disjoint_of_subset_left sdiff_subset hRZ) (congrArg card h2)
      have h4 : (R \ (R' ∩ R)).card < R.card :=
        card_lt_card (sdiff_ssubset inter_subset_right hi)
      omega
    · have h2 := m1 _ hiZ h0
      have h3 : (fl A B D Z (R' ∩ R)).card ≠ (fl A B D Z R).card := fun h => by
        have := m2 _ hiZ h; omega
      have h4 := fl_submod (A := A) (B := B) Z R' R
      have huZ : Disjoint (R' ∪ R) Z := disjoint_union_left.2 ⟨hR'Z, hRZ⟩
      have h5 : fl A B D Z (R' ∪ R) = ∅ := by
        by_contra h5
        have := m1 _ huZ (nonempty_iff_ne_empty.2 h5); omega
      have h6 := fl_sdiff' h5 huZ (subset_union_right (s₁ := R') (s₂ := R))
      have h7 := m2 _ (disjoint_of_subset_left sdiff_subset huZ) (congrArg card h6)
      have h8 : ((R' ∪ R) \ R).card + (R' ∩ R).card = R'.card := by
        rw [union_sdiff_right]; exact card_sdiff_add_card_inter R' R
      have := card_pos.2 hi
      omega
  -- the complement is at least as large
  have hcomp : R.card ≤ Rᶜ.card := by
    have h2 := fl_sdiff' (fl_all (A := A) (B := B) Z) disjoint_compl_left
      (fun p hp => mem_compl.2 (disjoint_left.1 hRZ hp) : R ⊆ Zᶜ)
    have h3 := m2 _ (disjoint_of_subset_left sdiff_subset disjoint_compl_left) (congrArg card h2)
    exact h3.trans (card_le_card fun p hp => mem_compl.2 (mem_sdiff.1 hp).2)
  have hk : k ≤ R.card := by
    by_contra h; push Not at h
    have := small R hRZ hRne h; omega
  have hcr := large R hk (hk.trans hcomp)
  -- triples that meet `R` and `Z`
  let K : Finset (G ⧸ D) → Finset G := fun P => univ.filter fun g =>
    (∃ p ∈ HardCase.tri A B D g, p ∈ P) ∧ ∃ p ∈ HardCase.tri A B D g, p ∈ Z
  have hcrK : HardCase.Pts.cr A B D R ≤ (fl A B D Z R).card + (K R).card := by
    refine (card_le_card (t := fl A B D Z R ∪ K R) fun g hg => ?_).trans (card_union_le _ _)
    obtain ⟨-, h2, p, hp, h3⟩ := mem_filter.1 hg
    by_cases h4 : p ∈ Z
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, p, hp, h4⟩)
    · exact mem_union_left _ (mem_fl.2 ⟨h2, p, hp, h3, h4⟩)
  -- the stabiliser
  let St : Finset T := univ.filter fun x => (R.image fun q => (x : G) • q) = R
  have hSt : St.card ≤ (fl A B D Z R).card := by
    obtain ⟨g₀, hg₀⟩ := hRF
    refine card_le_card_of_injOn (fun x : T => (x : G) * g₀) (fun x hx => ?_)
      (fun x _ y _ h => Subtype.ext (mul_right_cancel h))
    have hx' := (mem_filter.1 hx).2
    have := (fl_smul (x : G) (hT x x.2) R g₀).2 hg₀
    rwa [hx'] at this
  have hSt' : ∀ p : G ⧸ D, (univ.filter fun x : T => p ∈ R.image fun q => (x : G) • q).card ≤ St.card := by
    intro p
    rcases (univ.filter fun x : T => p ∈ R.image fun q => (x : G) • q).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · rw [h0]; simp
    · have hy' := (mem_filter.1 hy).2
      refine card_le_card_of_injOn (fun x : T => y⁻¹ * x) (fun x hx => ?_)
        (fun x _ z _ h => mul_left_cancel h)
      have hx' := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, hdis _ (y⁻¹ * x).2 ?_⟩
      rw [not_disjoint_iff]
      refine ⟨((y : G)⁻¹) • p, ?_, (mem_img _ _ _).1 hy'⟩
      rw [mem_img] at hx' ⊢
      have : ((y⁻¹ * x : T) : G)⁻¹ • ((y : G)⁻¹ • p) = (x : G)⁻¹ • p := by
        rw [smul_smul]; congr 1; push_cast; group
      rw [this]; exact hx'
  have hKx : ∀ x : T, (K (R.image fun q => (x : G) • q)).card = (K R).card := by
    intro x
    symm
    have key : ∀ g, ∀ P : G ⧸ D → Prop, (∃ p ∈ HardCase.tri A B D ((x : G) * g), P p) ↔
        ∃ p ∈ HardCase.tri A B D g, P ((x : G) • p) := by
      intro g P
      constructor
      · rintro ⟨p, hp, h⟩
        exact ⟨(x : G)⁻¹ • p, (mem_tri' _ _ _).1 hp, by rwa [smul_inv_smul]⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨(x : G) • p, (HardCase.Pts.mem_tri_smul _ _ _).2 hp, h⟩
    have hiff : ∀ g, (x : G) * g ∈ K (R.image fun q => (x : G) • q) ↔ g ∈ K R := by
      intro g
      simp only [K, mem_filter, mem_univ, true_and]
      rw [key, key]
      simp only [mem_img, inv_smul_smul, hT x x.2]
    refine card_bij (fun g _ => (x : G) * g) (fun g hg => (hiff g).2 hg)
      (fun _ _ _ _ h => mul_left_cancel h) (fun g hg => ⟨(x : G)⁻¹ * g, ?_, by simp⟩)
    rw [← hiff, mul_inv_cancel_left]; exact hg
  have hsum : Nat.card T * (K R).card ≤ Z.card * (3 * Nat.card D) * (3 * St.card) := by
    have e1 : ∑ x : T, (K (R.image fun q => (x : G) • q)).card = Nat.card T * (K R).card := by
      rw [sum_congr rfl fun x _ => hKx x, sum_const, smul_eq_mul, card_univ, Nat.card_eq_fintype_card]
    let Y := univ.filter fun g => ∃ p ∈ HardCase.tri A B D g, p ∈ Z
    have hY : Y.card ≤ Z.card * (3 * Nat.card D) := by
      calc Y.card ≤ (Z.biUnion fun p => univ.filter fun g => p ∈ HardCase.tri A B D g).card :=
            card_le_card fun g hg => by
              obtain ⟨-, p, hp, hpZ⟩ := mem_filter.1 hg
              exact mem_biUnion.2 ⟨p, hpZ, mem_filter.2 ⟨mem_univ _, hp⟩⟩
        _ ≤ ∑ p ∈ Z, (univ.filter fun g => p ∈ HardCase.tri A B D g).card := card_biUnion_le
        _ = _ := by rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul]
    have e2 : ∑ x : T, (K (R.image fun q => (x : G) • q)).card =
        ∑ g ∈ Y, (univ.filter fun x : T => ∃ p ∈ HardCase.tri A B D g, p ∈ R.image fun q => (x : G) • q).card := by
      simp only [K, card_filter]
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : ∃ p ∈ HardCase.tri A B D g, p ∈ Z
      · rw [if_pos h]; exact sum_congr rfl fun x _ => by simp only [h, and_true]
      · rw [if_neg h]; exact sum_eq_zero fun x _ => if_neg fun h' => h h'.2
    rw [← e1, e2]
    refine (sum_le_card_nsmul _ _ (3 * St.card) fun g _ => ?_).trans ?_
    · calc _ ≤ ((HardCase.tri A B D g).biUnion fun p =>
            univ.filter fun x : T => p ∈ R.image fun q => (x : G) • q).card :=
            card_le_card fun x hx => by
              obtain ⟨-, p, hp, h⟩ := mem_filter.1 hx
              exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨mem_univ _, h⟩⟩
        _ ≤ ∑ p ∈ HardCase.tri A B D g, St.card := card_biUnion_le.trans (sum_le_sum fun p _ => hSt' p)
        _ = 3 * St.card := by rw [sum_const, H.tri_card, smul_eq_mul]
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hY
  have hT0 : 0 < Nat.card T := Nat.card_pos
  have hK : (K R).card ≤ 54 * Nat.card D ^ 2 := by
    refine Nat.le_of_mul_le_mul_left (hsum.trans ?_) hT0
    calc Z.card * (3 * Nat.card D) * (3 * St.card)
        ≤ (2 * Nat.card T) * (3 * Nat.card D) * (3 * (3 * Nat.card D)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hZT) (Nat.mul_le_mul_left 3 (hSt.trans hF.le))
      _ = Nat.card T * (54 * Nat.card D ^ 2) := by ring
  omega

/-- Crossing triples of a small set, from its inner edges. -/
lemma fl_edges {Z S : Finset (G ⧸ D)} (hS : Disjoint S Z)
    (hone : ∀ g, ∀ p ∈ HardCase.tri A B D g, p ∉ Z → ((HardCase.tri A B D g).filter (· ∈ Z)).card ≤ 1) :
    S.card * (3 * Nat.card D) ≤ (fl A B D Z S).card +
      6 * (univ.filter fun x : G => (x : G ⧸ D) ∈ S ∧ ((x * A : G) : G ⧸ D) ∈ S).card := by
  have h1 := H.cr_pairs S
  have h2 := cod_edges H S
  let Y := univ.filter fun g => ∃ p ∈ HardCase.tri A B D g, p ∈ S ∧ ∃ q ∈ HardCase.tri A B D g, q ∈ S ∧ p ≠ q
  have h3 : HardCase.Pts.cr A B D S ≤ (fl A B D Z S).card + Y.card := by
    refine (card_le_card (t := fl A B D Z S ∪ Y) fun g hg => ?_).trans (card_union_le _ _)
    obtain ⟨-, ⟨p, hp, hpS⟩, -⟩ := mem_filter.1 hg
    by_cases h4 : g ∈ fl A B D Z S
    · exact mem_union_left _ h4
    refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, p, hp, hpS, ?_⟩)
    have h5 := hone g p hp (disjoint_left.1 hS hpS)
    have h6 := card_filter_add_card_filter_not (s := HardCase.tri A B D g) (· ∈ Z)
    rw [H.tri_card] at h6
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne (s := (HardCase.tri A B D g).filter (¬ · ∈ Z)) (by omega) p
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    refine ⟨q, hq1, ?_, hqp.symm⟩
    by_contra h7
    exact h4 (mem_fl.2 ⟨⟨p, hp, hpS⟩, q, hq1, h7, hq2⟩)
  have h4 : 2 * Y.card ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, HardCase.Pts.cod A B D p q := by
    have e : ∑ p ∈ S, ∑ q ∈ S.erase p, HardCase.Pts.cod A B D p q = ∑ g : G, ∑ p ∈ S, ∑ q ∈ S.erase p,
        (if p ∈ HardCase.tri A B D g ∧ q ∈ HardCase.tri A B D g then 1 else 0) := by
      have e0 : ∀ p q, HardCase.Pts.cod A B D p q = ∑ g : G,
          (if p ∈ HardCase.tri A B D g ∧ q ∈ HardCase.tri A B D g then 1 else 0) := fun p q => by
        unfold HardCase.Pts.cod; rw [card_filter]
      rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => e0 p q]
      rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    rw [e, card_filter, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs with h
    · obtain ⟨p, hp, hpS, q, hq, hqS, hne⟩ := h
      have t : ∀ p ∈ S, p ∈ HardCase.tri A B D g → (∃ q ∈ S, q ∈ HardCase.tri A B D g ∧ p ≠ q) →
          1 ≤ ∑ q ∈ S.erase p, (if p ∈ HardCase.tri A B D g ∧ q ∈ HardCase.tri A B D g then 1 else 0) := by
        rintro p hpS hp ⟨q, hqS, hq, hne⟩
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hne.symm, hqS⟩))
        rw [if_pos ⟨hp, hq⟩]
      have t1 := t p hpS hp ⟨q, hqS, hq, hne⟩
      have t2 := t q hqS hq ⟨p, hpS, hp, hne.symm⟩
      have := add_le_sum (f := fun p => ∑ q ∈ S.erase p,
        (if p ∈ HardCase.tri A B D g ∧ q ∈ HardCase.tri A B D g then 1 else 0)) (fun _ _ => Nat.zero_le _) hpS hqS hne
      omega
    · simp
  omega

end Cross

/-! ### The theorem -/

section Main
variable {m l N : ℕ} {G : Type u} [Group G] [Fintype G] {f : Tri m l →* G}

/-- **Theorem R, for one quotient.** `N` bounds the number of letters `a` in each half of a
relation. -/
theorem hamilton_R [DecidableEq G] (hm : 5 ≤ m) (hodd : Odd m) (hl : 4 ≤ l)
    (hN : 128 * m + 2 * l + 8 ≤ N) (hS : NoShortRel f (ta m l) (tb m l) (tc m l) N)
    (hf : Function.Surjective f) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({f (ta m l), f (tb m l), f (tc m l)} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  have E := tri_geo d (show 3 ≤ m by omega) hl
  have hm0 : 0 < m := by omega
  have H := E.pts hS hf (by omega)
  have ho : ∀ x : G, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 =>
    orderOf_eq_prime (by rw [pow_two, h1]) h2
  obtain ⟨n1, n2, -, -, -, -⟩ := b_ne d hm hl
  have hc0 : tc m l ≠ 1 := fun h => E.bc_c 0 (by rw [h]; simp)
  have hb1 : f (tb m l) ≠ 1 := fun h1 => n1 (inj_D hS bD (Subgroup.one_mem _) (by rw [h1, map_one]))
  have hc1 : f (tc m l) ≠ 1 := fun h1 => hc0 (inj_D hS cD (Subgroup.one_mem _) (by rw [h1, map_one]))
  have hbc : f (tb m l) ≠ f (tc m l) := fun h1 => n2 (inj_D hS bD cD h1)
  have ha1 : f (ta m l) ≠ 1 := fun h1 => H.a_notMem (by rw [h1]; exact Subgroup.one_mem _)
  have hab : f (ta m l) ≠ f (tb m l) := fun h1 => H.a_notMem (by rw [h1]; exact f_mem f bD)
  have hac : f (ta m l) ≠ f (tc m l) := fun h1 => H.a_notMem (by rw [h1]; exact f_mem f cD)
  have I : TheoremD.Invs (f (ta m l)) (f (tb m l)) (f (tc m l)) :=
    ⟨H.a2, H.b2, H.c2, ha1, hb1, hc1, hab, hac, hbc⟩
  have oa := ho _ H.a2 ha1; have ob := ho _ H.b2 hb1; have oc := ho _ H.c2 hc1
  have h3 : (f (ta m l) * f (tb m l)) ^ 3 = 1 := by rw [← map_mul, ← map_pow, E.ab3, map_one]
  by_cases hv : Even (Nat.card (G ⧸ DD f (tb m l) (tc m l)))
  swap
  · exact HardCase.cycle_of_odd I oa ob oc H.gen h3 hv
  by_cases hbip : (SimpleGraph.mulCayley ({f (ta m l), f (tb m l), f (tc m l)} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite _ _ _ oa ob oc hab hac hbc H.gen h3 hbip
  obtain ⟨χ, L⟩ := HardCase.exists_loop oa ob oc hab hac hbc H.gen h3 hbip hv
  have Q : Quot m l N f χ := ⟨hm, hl, by omega, hS, hf, fun g => by
    have s : ∀ i, sgn m l (PresentedGroup.of i) = -1 := sgn_gen
    induction g using tri_induction with
    | ha => rw [L.xa]; exact (s 0).symm
    | hb => rw [L.xb]; exact (s 1).symm
    | hc => rw [L.xc]; exact (s 2).symm
    | h1 => simp
    | hmul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]⟩
  -- orders
  have hom : orderOf (f (tb m l) * f (tc m l)) = m := by
    have h1 : ∀ i, (f (tb m l) * f (tc m l)) ^ i = 1 → m ∣ i := fun i h => by
      rw [← map_mul, ← map_pow] at h
      exact E.bc_ord i (inj_D hS (Subgroup.pow_mem _ (Subgroup.mul_mem _ bD cD) i) (Subgroup.one_mem _)
        (by rw [h, map_one]))
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (by rw [← map_mul, ← map_pow, E.bcm, map_one]))
      (h1 _ (pow_orderOf_eq_one _))
  have hD : Nat.card (DD f (tb m l) (tc m l)) = 2 * m := by
    rw [PathTheorem.card_dihedral I, hom]
  have hdeg := (E.degree hS hf hm0 (by omega)).2
  have hring := Q.ring H
  let Z : Finset (G ⧸ DD f (tb m l) (tc m l)) := univ.filter fun p =>
    p ∈ HardCase.loopPoints (f (ta m l)) (f (tb m l)) (f (tc m l)) (DD f (tb m l) (tc m l))
  have hZ : ∀ p, p ∈ Z ↔ p ∈ HardCase.loopPoints (f (ta m l)) (f (tb m l)) (f (tc m l))
      (DD f (tb m l) (tc m l)) := fun p => by simp [Z]
  -- a triple with a point outside the loop has at most one point on it
  have hone : ∀ g, ∀ p ∈ HardCase.tri (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) g, p ∉ Z →
      ((HardCase.tri (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) g).filter (· ∈ Z)).card ≤ 1 := by
    intro g p hp hpZ
    by_contra h
    push Not at h
    obtain ⟨q, hq, r, hr, hqr⟩ := one_lt_card.1 h
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨i, hi⟩ := hring g ⟨q, hq1, r, hr1, hqr, (hZ q).1 hq2, (hZ r).1 hr2⟩
    have h4 := HardCase.tri_of_mem H (g := HardCase.turn (f (ta m l)) (f (tb m l)) (f (tc m l)) ^ i) hi
    rw [mul_inv_cancel_left] at h4
    rw [h4] at hp
    apply hpZ
    rw [hZ]
    simp only [HardCase.tri, mem_insert, mem_singleton] at hp
    rw [Quot.mem_loop]
    rw [Quot.turn_eq] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨i, 1, Or.inl rfl, by rw [map_one, mul_one, zpow_natCast]⟩
    · exact ⟨i, ta m l, Or.inr rfl, by rw [zpow_natCast]⟩
    · refine ⟨(i + 1 : ℕ), 1, Or.inl rfl, ?_⟩
      rw [map_one, mul_one, zpow_natCast, pow_succ, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      have h5 := tau_next (tau m l ^ i)
      have h6 := f_mem f h5
      rw [map_mul, map_inv] at h6
      exact (QuotientGroup.eq.2 h6).symm
  refine HardCase.loop_sides_hamiltonian _ _ _ oa ob oc hab hac hbc H.gen h3 hbip hv
    (by rw [hdeg, hD]; omega) Q.three_le (by rw [hom]; exact hodd) Q.two_k hring (Q.loopF (by omega)) Z hZ ?_
  -- (Z2)
  intro S hSZ ⟨x, y, hx, hy, hxy⟩
  have hne : (fl (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z S).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have key : ∀ u v : {p // p ∉ Z}, (HardCase.outGraph (f (ta m l)) (f (tb m l))
        (DD f (tb m l) (tc m l)) Z).Reachable u v → u.1 ∈ S → v.1 ∈ S := by
      rintro u v ⟨w⟩
      induction w with
      | nil => exact id
      | @cons u v w' h _ ih =>
        intro hu
        refine ih ?_
        obtain ⟨-, g, h1, h2⟩ := h
        by_contra h3
        have : g ∈ fl (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z S :=
          mem_fl.2 ⟨⟨_, h1, hu⟩, _, h2, h3, v.2⟩
        rw [h0] at this; exact notMem_empty _ this
    exact hy (key x y hxy hx)
  have hZ2 := few_crossing H (Subgroup.zpowers (f (tau m l))) Z ?_ ?_ (64 * m) ?_ ?_ S hSZ hne
  · unfold HardCase.Z2
    refine hZ2.trans (le_of_eq ?_)
    unfold fl; congr
  · rintro _ ⟨i, rfl⟩ p
    have key : ∀ (i : ℤ) p, p ∈ Z → f (tau m l) ^ i • p ∈ Z := by
      intro i p hp
      rw [hZ, Quot.mem_loop] at hp ⊢
      obtain ⟨j, s, hs, rfl⟩ := hp
      exact ⟨i + j, s, hs, by rw [zpow_add, mul_assoc]; rfl⟩
    refine ⟨fun h => ?_, key i p⟩
    have := key (-i) _ h
    rwa [zpow_neg, inv_smul_smul] at this
  · have h1 : Z.card = 2 * orderOf (f (tau m l)) := by
      have := Q.two_k
      rw [Quot.turn_eq] at this
      rw [← this, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
    rw [h1, Nat.card_zpowers]
  · intro S hS' hSne hk
    have h1 := fl_edges H hS' hone
    have h2 := E.edges_le' hS hf hm0 (by omega) S hSne (by omega)
    obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := card_pos.2 hSne; omega⟩
    rw [hD] at h1 ⊢
    rw [hn] at h1 h2
    have h3 : (n + 1) * (3 * (2 * m)) = n * (6 * m) + 6 * m := by ring
    have h4 : n * 24 ≤ n * (6 * m) := Nat.mul_le_mul_left n (by omega)
    omega
  · intro S h1 h2
    refine lt_of_lt_of_le ?_ (E.large_cut hS hf hm0 (k := 64 * m) (by omega) (by omega) S h1 h2)
    rw [hD]
    clear_value Z
    clear * - hm
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 3 * (2 * (5 + z)) - 12 = 18 + 6 * z by omega]
    nlinarith [Nat.zero_le (z * z)]

end Main

/-- `NoShortRel` from a condition on words. -/
lemma noShortRel_of_words {m l N : ℕ} (hm : 5 ≤ m) (hl : 4 ≤ l) {G : Type u} [Group G] {f : Tri m l →* G}
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * m * (2 * N + 1) →
      val (f (ta m l)) (f (tb m l)) (f (tc m l)) L = 1 → val (ta m l) (tb m l) (tc m l) L = 1) :
    NoShortRel f (ta m l) (tb m l) (tc m l) N := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  have E := tri_geo d (show 3 ≤ m by omega) hl
  intro g hg h1
  obtain ⟨h0, w, hw, w', hw', δ, hδ, rfl⟩ := hg
  obtain ⟨L, l1, rfl⟩ := E.word_M (by omega) _ hw
  obtain ⟨L', l2, rfl⟩ := E.word_M (by omega) _ hw'
  obtain ⟨L'', l3, rfl⟩ := E.word_D (by omega) hδ
  have e : val (ta m l) (tb m l) (tc m l) (L.reverse ++ L' ++ L'') = (val (ta m l) (tb m l) (tc m l) L)⁻¹ *
      val (ta m l) (tb m l) (tc m l) L' * val (ta m l) (tb m l) (tc m l) L'' := by
    rw [val_append, val_append, val_reverse E.a2 E.b2 E.c2]
  apply h0
  rw [← e]
  refine hshort _ ?_ ?_
  · simp only [List.length_append, List.length_reverse]
    calc L.length + L'.length + L''.length ≤ N * (2 * m) + N * (2 * m) + 2 * m := by omega
      _ = 2 * m * (2 * N + 1) := by ring
  · rw [← val_map, e]; exact h1

/-- A homomorphism from the triangle group. -/
lemma exists_hom {m l : ℕ} {G : Type u} [Group G] {a b c : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1) :
    ∃ f : Tri m l →* G, f (ta m l) = a ∧ f (tb m l) = b ∧ f (tc m l) = c := by
  have hr : ∀ r ∈ rels m l, FreeGroup.lift ![a, b, c] r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    exacts [ha, hb, hc, hab, hbc, hac]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr,
    PresentedGroup.toGroup.of hr⟩

lemma surj_of_gen {m l : ℕ} {G : Type u} [Group G] {f : Tri m l →* G}
    (h : Subgroup.closure {f (ta m l), f (tb m l), f (tc m l)} = ⊤) : Function.Surjective f := by
  rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← tgen, MonoidHom.map_closure,
    Set.image_insert_eq, Set.image_pair, h]

lemma theoremR_aux {m l : ℕ} (hm : 5 ≤ m) (hodd : Odd m) (hl : 4 ≤ l)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1)
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * m * (2 * (128 * m + 2 * l + 8) + 1) → val a b c L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨f, rfl, rfl, rfl⟩ := exists_hom (m := m) (l := l) ha hb hc hab hbc hac
  exact hamilton_R hm hodd hl le_rfl (noShortRel_of_words hm hl hshort) (surj_of_gen hgen)

/-- Exchange of `a` and `b` in a word. -/
lemma val_swap {G : Type u} [Group G] (a b c : G) (L : List (Fin 3)) :
    val a b c (L.map (Equiv.swap 0 1)) = val b a c L := by
  unfold val
  rw [List.map_map]
  congr 2
  funext i
  rcases fin3 i with rfl | rfl | rfl <;> simp [Function.comp, Equiv.swap_apply_def]

/-- **Theorem R** of `NO_SHORT_RELATIONS.md` with an explicit bound. Let `l, m ≥ 4`, at least one of
them odd, and let `G` be a finite group generated by `a`, `b`, `c` with
`a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1`. If every word of length at most
`2 (m + l) (256 (m + l) + 17)` that is 1 in `G` is a consequence of these relations, then the
Cayley graph of `G` has a Hamilton cycle. -/
theorem theoremR_words (m l : ℕ) (hm : 4 ≤ m) (hl : 4 ≤ l) (hodd : Odd m ∨ Odd l)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1)
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * (m + l) * (256 * (m + l) + 17) → val a b c L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hle : ∀ x y : ℕ, 2 * x * (2 * (128 * x + 2 * y + 8) + 1) ≤ 2 * (x + y) * (256 * (x + y) + 17) := by
    intro x y
    exact Nat.mul_le_mul (by omega) (by omega)
  have h5 : ∀ x : ℕ, 4 ≤ x → Odd x → 5 ≤ x := fun x h4 ⟨j, hj⟩ => by omega
  rcases hodd with hodd | hodd
  · exact theoremR_aux (h5 m hm hodd) hodd hl a b c hgen ha hb hc hab hbc hac
      fun L hL h => hshort L (hL.trans (hle m l)) h
  · have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
    rw [hs] at hgen ⊢
    have hba : ∀ {K : Type} [Group K] {x y : K}, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 3 = 1 → (y * x) ^ 3 = 1 := by
      intro K _ x y hx hy h
      have : y * x = (x * y)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by rwa [← pow_two]),
          inv_eq_of_mul_eq_one_left (by rwa [← pow_two])]
      rw [this, inv_pow, h, inv_one]
    have hba' : (b * a) ^ 3 = 1 := by
      have : b * a = (a * b)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by rwa [← pow_two]),
          inv_eq_of_mul_eq_one_left (by rwa [← pow_two])]
      rw [this, inv_pow, hab, inv_one]
    refine theoremR_aux (h5 l hl hodd) hodd hm b a c hgen hb ha hc hba' hac hbc fun L hL h => ?_
    have h1 := hshort (L.map (Equiv.swap 0 1)) (by
      rw [List.length_map]; exact hL.trans ((hle l m).trans (by rw [add_comm l m]))) (by rwa [val_swap])
    rw [val_swap] at h1
    obtain ⟨φ, e1, e2, e3⟩ := exists_hom (m := m) (l := l) (a := tb l m) (b := ta l m) (c := tc l m)
      (by rw [pow_two]; exact tb2) (by rw [pow_two]; exact ta2) (by rw [pow_two]; exact tc2)
      (hba (by rw [pow_two]; exact ta2) (by rw [pow_two]; exact tb2) tab) tac tbc
    have h2 := congrArg φ h1
    rwa [val_map, e1, e2, e3, map_one] at h2

/-- **Theorem R**, for the quotients of `Δ`: the elements `≠ 1` of a finite set must not become
trivial. -/
theorem theoremR (m l : ℕ) (hm : 4 ≤ m) (hl : 4 ≤ l) (hodd : Odd m ∨ Odd l) :
    ∃ S : Finset (Tri m l), 1 ∉ S ∧ ∀ (N : Subgroup (Tri m l)) [N.Normal] [N.FiniteIndex],
      (∀ s ∈ S, s ∉ N) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley
        ({(ta m l : Tri m l ⧸ N), (tb m l : Tri m l ⧸ N), (tc m l : Tri m l ⧸ N)} :
          Set (Tri m l ⧸ N))).Walk g g, w.IsHamiltonianCycle := by
  let R := 2 * (m + l) * (256 * (m + l) + 17)
  have hfin : {g : Tri m l | g ≠ 1 ∧ ∃ L : List (Fin 3), L.length ≤ R ∧ val (ta m l) (tb m l) (tc m l) L = g}.Finite := by
    refine ((List.finite_length_le (Fin 3) R).image fun L => val (ta m l) (tb m l) (tc m l) L).subset ?_
    rintro g ⟨-, L, h1, h2⟩
    exact ⟨L, h1, h2⟩
  refine ⟨hfin.toFinset, fun h1 => ((hfin.mem_toFinset).1 h1).1 rfl, fun N _ _ hN => ?_⟩
  haveI : Fintype (Tri m l ⧸ N) := Fintype.ofFinite _
  have hq : ∀ x : Tri m l, (x : Tri m l ⧸ N) = QuotientGroup.mk' N x := fun _ => rfl
  have hp : ∀ {x : Tri m l} {k : ℕ}, x ^ k = 1 → (x : Tri m l ⧸ N) ^ k = 1 := fun {x k} h => by
    rw [hq, ← map_pow, h, map_one]
  refine theoremR_words m l hm hl hodd _ _ _ ?_ (hp (by rw [pow_two]; exact ta2)) (hp (by rw [pow_two]; exact tb2))
    (hp (by rw [pow_two]; exact tc2)) (hp tab) (hp tbc) (hp tac) fun L hL h => ?_
  · have h1 := congrArg (Subgroup.map (QuotientGroup.mk' N)) (tgen (m := m) (l := l))
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective N)] at h1
    exact h1
  · by_contra h1
    refine hN _ ((hfin.mem_toFinset).2 ⟨h1, L, hL, rfl⟩) ((QuotientGroup.eq_one_iff _).1 ?_)
    rw [hq, val_map]; exact h

/-- **Corollary.** If each element `≠ 1` of `Δ` becomes trivial in only finitely many of the
quotients `Δ / N i`, then all but finitely many of their Cayley graphs have a Hamilton cycle. -/
theorem corollaryR (m l : ℕ) (hm : 4 ≤ m) (hl : 4 ≤ l) (hodd : Odd m ∨ Odd l) {ι : Type*}
    (N : ι → Subgroup (Tri m l)) [∀ i, (N i).Normal] [∀ i, (N i).FiniteIndex]
    (h : ∀ g : Tri m l, g ≠ 1 → {i | g ∈ N i}.Finite) :
    {i | ¬ ∃ g, ∃ w : (SimpleGraph.mulCayley
        ({(ta m l : Tri m l ⧸ N i), (tb m l : Tri m l ⧸ N i), (tc m l : Tri m l ⧸ N i)} :
          Set (Tri m l ⧸ N i))).Walk g g, w.IsHamiltonianCycle}.Finite := by
  obtain ⟨S, h1, h2⟩ := theoremR m l hm hl hodd
  refine (S.finite_toSet.biUnion fun s hs => h s fun h' => h1 (h' ▸ hs)).subset fun i hi => ?_
  by_contra h3
  refine hi (h2 (N i) fun s hs h4 => h3 ?_)
  exact Set.mem_biUnion (x := s) hs h4

end NoShort

