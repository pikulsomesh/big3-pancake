import ReflFine.Sys

/-! Bags of points of five kinds, with the conditions for the count with `m = 45` lines at a point and at most four common
neighbours. The files of this folder follow `ReflTiny`, with sharper bounds for blocks with few points. -/

namespace ReflCells45

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]

/-- The numbers for which the count works: two points on a line have at most `L` common neighbours, and a large
part gives a block the `W`-th part of its lines. -/
def Ok (m L W : ℕ) : Prop :=
  L = 4 ∧ (W = 12 ∨ W = 3) ∧ m = 45

/-- The conditions. Two points on a line have at most `L` common neighbours. -/
structure Sy (tr : T → Finset P) (bag : P → V) (C M₀ M₁ : Finset P) (P₀ P₁ : P) (m L W : ℕ) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (At tr p).card = m
  two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2
  h0 : P₀ ∈ C
  h1 : P₁ ∈ C
  h01 : P₀ ≠ P₁
  C4 : C.card ≤ 4
  fC : fb bag (bag P₀) = C
  dis : ∀ p ∈ C, p ∉ M₀ ∧ p ∉ M₁
  ty : ∀ v, v = bag P₀ ∨ TJ bag M₀ M₁ v ∨ TW tr bag L M₀ M₁ v ∨ TW tr bag L M₁ M₀ v ∨ TS bag M₀ M₁ v
  cJ : (M₀ ∩ M₁).card + 2 ≤ L
  nr₀ : ∀ p ∈ M₀, uln tr bag M₀ p + 2 ≤ 2 * L
  nr₁ : ∀ p ∈ M₁, uln tr bag M₁ p + 2 ≤ 2 * L
  pr₀ : ∀ p q, p ∈ M₀ → p ∉ M₁ → q ∈ M₀ → q ∉ M₁ → p ≠ q → bag p = bag q → ∀ X, P₀ ∉ X →
    lnk tr X p + lnk tr X q + 2 ≤ 2 * X.card + 2 * L
  pr₁ : ∀ p q, p ∈ M₁ → p ∉ M₀ → q ∈ M₁ → q ∉ M₀ → p ≠ q → bag p = bag q → ∀ X, P₁ ∉ X →
    lnk tr X p + lnk tr X q + 2 ≤ 2 * X.card + 2 * L
  pr₂ : ∀ p q t, p ∈ tr t → q ∈ tr t → p ≠ q → ∀ X, lnk tr X p + lnk tr X q ≤ 2 * X.card + 2 * L
  uJ : ∀ p ∈ M₀ ∩ M₁, uln tr bag (M₀ ∪ M₁) p + 8 ≤ 4 * L
  mt : ∀ p ∈ M₀ ∪ M₁, p ∉ M₀ ∩ M₁ → 2 ≤ mates tr bag p
  ov : ∀ p, 2 * ovr tr bag p + 2 ≤ m + 3 * L
  tot : 2 * ∑ p ∈ Cᶜ, ovr tr bag p ≤ M₀.card + M₁.card + 4 * L + 16
  eM : M₀.card = M₁.card
  pole₀ : 2 * un tr bag P₀ + 12 ≤ M₀.card + 4 * C.card + 4 * L
  pole₁ : 2 * un tr bag P₁ + 12 ≤ M₁.card + 4 * C.card + 4 * L
  pole' : M₀.card + M₁.card ≤ 2 * (un tr bag P₀ + un tr bag P₁)
  low : ∀ p ∈ C, p ≠ P₀ → p ≠ P₁ → lnk tr (M₀ ∪ M₁) p + 4 ≤ 4 * L
  cM : M₀.card + M₁.card + 6 ≤ 2 * m
  cut : ∀ (k : ℕ) (A : Finset P), 1 ≤ k → 3 * k + L ≤ 2 * m → k ≤ A.card → k ≤ Aᶜ.card →
    k * (2 * m) ≤ 2 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card + k * (k + L)
  co : ∀ p q t, p ∈ tr t → q ∈ tr t → p ≠ q → ∀ X : Finset P, (X.filter fun x => (∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p) ∧
    ∃ t, q ∈ tr t ∧ x ∈ tr t ∧ x ≠ q).card ≤ L
  adj : ∃ t, P₀ ∈ tr t ∧ P₁ ∈ tr t
  ok : Ok m L W

lemma Ok.nums {m L W : ℕ} (h : Ok m L W) : 41 ≤ m ∧ m ≤ 170 ∧ 2 ≤ L ∧ L ≤ 8 ∧ 3 ≤ W ∧ 3 * L + 20 ≤ m := by
  unfold Ok at h; omega

variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

lemma Sy.twelve (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) : Sy tr bag C M₀ M₁ P₀ P₁ m L 12 :=
  { H with ok := ⟨H.ok.1, Or.inl rfl, H.ok.2.2⟩ }

/-- The number `W` is only used in the condition on the numbers. -/
lemma Sy.three (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) : Sy tr bag C M₀ M₁ P₀ P₁ m L 3 :=
  { H with ok := ⟨H.ok.1, Or.inr rfl, H.ok.2.2⟩ }

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W)
include H

/-- The lines at `p` with another point in `X`, by the points of `X`. -/
lemma Sy.lnk_le (X : Finset P) (p : P) : lnk tr X p ≤ 2 * (X.erase p).card := by
  have h : ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ X) ⊆
      (X.erase p).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
    intro t ht
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨q, mem_erase.2 ⟨h3, h4⟩, mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2⟩⟩
  refine (card_le_card h).trans ?_
  rw [mul_comm]
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q hq => H.two _ _ (ne_of_mem_erase hq).symm)

lemma Sy.lnk_le' (X : Finset P) (p : P) : lnk tr X p ≤ 2 * X.card :=
  (H.lnk_le X p).trans (Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _)))

lemma Sy.surj : Function.Surjective bag := by
  intro v
  have h : ∀ {p}, p ∈ fb bag v → ∃ p, bag p = v := fun {p} h => ⟨p, mem_fb.1 h⟩
  rcases H.ty v with h1 | ⟨y, x, x', -, -, -, -, -, -, e⟩ | ⟨x, x', -, -, -, -, -, e, -⟩ |
    ⟨x, x', -, -, -, -, -, e, -⟩ | ⟨x, -, -, e⟩
  · exact ⟨_, h1.symm⟩
  all_goals exact h (p := x) (by rw [e]; simp)

/-- the lines at `p` with another point of its bag -/
lemma mates_le (p : P) : mates tr bag p ≤ 2 * ((fb bag (bag p)).card - 1) := by
  have h1 : mates tr bag p ≤ lnk tr (fb bag (bag p)) p := by
    refine card_le_card fun t ht => ?_
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, q, h2, h3, mem_fb.2 h4⟩
  have h2 := H.lnk_le (fb bag (bag p)) p
  rw [card_erase_of_mem (mem_fb.2 rfl)] at h2
  exact h1.trans h2

end

/-- What the kinds mean. -/
lemma Sy.kind (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (v : V) :
    (kd tr bag L M₀ M₁ P₀ v = 0 ∧ fb bag v = C) ∨ (kd tr bag L M₀ M₁ P₀ v = 1 ∧ TJ bag M₀ M₁ v) ∨
    (kd tr bag L M₀ M₁ P₀ v = 2 ∧ TW tr bag L M₀ M₁ v) ∨
    (kd tr bag L M₀ M₁ P₀ v = 3 ∧ TW tr bag L M₁ M₀ v) ∨
    (kd tr bag L M₀ M₁ P₀ v = 4 ∧ TS bag M₀ M₁ v) := by
  unfold kd
  have h := H.ty v
  have h' := H.fC
  split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨rfl, h1 ▸ h'⟩
  · exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by tauto⟩)))

end ReflCells45
