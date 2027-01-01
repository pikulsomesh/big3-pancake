import ReflMap.Parts
import ReflFine.Arith

/-! Bags of points of five kinds, with the conditions that are used in the sharp count. -/

namespace ReflFine

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]

/-- the points of a bag -/
noncomputable def fb (bag : P → V) (v : V) : Finset P := univ.filter fun p => bag p = v

/-- the usable lines at `p` with another point in `X` -/
noncomputable def uln (tr : T → Finset P) (bag : P → V) (X : Finset P) (p : P) : ℕ :=
  ((At tr p).filter fun t => Us tr bag t ∧ ∃ q ∈ tr t, q ≠ p ∧ q ∈ X).card

/-- a bag with a point in both bands -/
def TJ (bag : P → V) (M₀ M₁ : Finset P) (v : V) : Prop :=
  ∃ y x x', y ∈ M₀ ∧ y ∈ M₁ ∧ x ∈ M₀ ∧ x ∉ M₁ ∧ x' ∈ M₁ ∧ x' ∉ M₀ ∧ fb bag v = {y, x, x'}

/-- a bag with two points in `M₀` -/
def TW (tr : T → Finset P) (bag : P → V) (L : ℕ) (M₀ M₁ : Finset P) (v : V) : Prop :=
  ∃ x x', x ≠ x' ∧ x ∈ M₀ ∧ x ∉ M₁ ∧ x' ∈ M₀ ∧ x' ∉ M₁ ∧ fb bag v = {x, x'} ∧
    ∀ X, lnk tr X x + lnk tr X x' ≤ 2 * X.card + 2 * L

/-- a bag with one point -/
def TS (bag : P → V) (M₀ M₁ : Finset P) (v : V) : Prop :=
  ∃ x, x ∉ M₀ ∧ x ∉ M₁ ∧ fb bag v = {x}

/-- The conditions. Two points on a line have at most `L` common neighbours. -/
structure Sy (tr : T → Finset P) (bag : P → V) (C M₀ M₁ : Finset P) (P₀ P₁ : P) (m L : ℕ) : Prop where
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
  nr₀ : ∀ p ∈ M₀, lnk tr M₀ p ≤ 2 * L
  nr₁ : ∀ p ∈ M₁, lnk tr M₁ p ≤ 2 * L
  uJ : ∀ p ∈ M₀ ∩ M₁, uln tr bag (M₀ ∪ M₁) p + 8 ≤ 4 * L
  mt : ∀ p ∈ M₀ ∪ M₁, p ∉ M₀ ∩ M₁ → 2 ≤ mates tr bag p
  ov : ∀ p, 2 * ovr tr bag p ≤ m + 3 * L + 4
  tot : 2 * ∑ p ∈ Cᶜ, ovr tr bag p ≤ M₀.card + M₁.card + 4 * L + 24
  pole₀ : 4 * un tr bag P₀ ≤ M₀.card + M₁.card + 8 * L + 24
  pole₁ : 4 * un tr bag P₁ ≤ M₀.card + M₁.card + 8 * L + 24
  pole' : M₀.card + M₁.card ≤ 2 * (un tr bag P₀ + un tr bag P₁)
  low : ∀ p ∈ C, p ≠ P₀ → p ≠ P₁ → lnk tr (M₀ ∪ M₁) p ≤ 4 * L
  cM : M₀.card + M₁.card + 6 ≤ 2 * m
  cut : ∀ (k : ℕ) (A : Finset P), 1 ≤ k → 3 * k + L ≤ 2 * m → k ≤ A.card → k ≤ Aᶜ.card →
    k * (2 * m) ≤ 2 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card + k * (k + L)
  hm : 85 ≤ m
  hL : 18 * L + 21 ≤ m
  hQ : L * L + 8 * L + 32 ≤ m

variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

lemma mem_fb {v : V} {p : P} : p ∈ fb bag v ↔ bag p = v := by simp [fb]

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L)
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

omit H in
lemma uln_le (X : Finset P) (p : P) : uln tr bag X p ≤ lnk tr X p :=
  card_le_card fun t ht => by
    obtain ⟨h1, -, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, h2⟩

omit H in
lemma uln_union (X Y : Finset P) (p : P) : uln tr bag (X ∪ Y) p ≤ uln tr bag X p + uln tr bag Y p := by
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  obtain ⟨h1, hu, q, h2, h3, h4⟩ := mem_filter.1 ht
  rcases mem_union.1 h4 with h4 | h4
  exacts [mem_union_left _ (mem_filter.2 ⟨h1, hu, q, h2, h3, h4⟩),
    mem_union_right _ (mem_filter.2 ⟨h1, hu, q, h2, h3, h4⟩)]

omit H in
/-- Points in the bag of `p` are not on usable lines at `p`. -/
lemma uln_mono {X Y : Finset P} {p : P} (h : ∀ q ∈ X, bag q ≠ bag p → q ∈ Y) :
    uln tr bag X p ≤ uln tr bag Y p :=
  card_le_card fun t ht => by
    obtain ⟨h1, hu, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, hu, q, h2, h3, h q h4 fun e => h3 (hu q h2 p (mem_At.1 h1) e)⟩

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

/-! ### The kinds -/

/-- the kind of a bag -/
noncomputable def kd (tr : T → Finset P) (bag : P → V) (L : ℕ) (M₀ M₁ : Finset P) (P₀ : P) (v : V) : Fin 5 :=
  if v = bag P₀ then 0 else if TJ bag M₀ M₁ v then 1 else if TW tr bag L M₀ M₁ v then 2 else
    if TW tr bag L M₁ M₀ v then 3 else 4

variable (N : Normal (ta tr bag))

/-- the bags of one kind in a part -/
noncomputable def ki (L : ℕ) (M₀ M₁ : Finset P) (P₀ : P) (Y : N.P) (i : Fin 5) : Finset V :=
  (univ.filter fun v => N.π v = Y).filter fun v => kd tr bag L M₀ M₁ P₀ v = i

/-- their number -/
noncomputable def cn (L : ℕ) (M₀ M₁ : Finset P) (P₀ : P) (Y : N.P) (i : Fin 5) : ℕ :=
  (ki N L M₀ M₁ P₀ Y i).card

lemma sum_ki (Y : N.P) (f : V → ℚ) : ∑ v ∈ univ.filter (fun v => N.π v = Y), f v =
    ∑ i, ∑ v ∈ ki N L M₀ M₁ P₀ Y i, f v :=
  (sum_fiberwise _ _ _).symm

lemma sum_ki_le (Y : N.P) (f : V → ℚ) (c : Fin 5 → ℚ)
    (h : ∀ v, N.π v = Y → f v ≤ c (kd tr bag L M₀ M₁ P₀ v)) :
    ∑ v ∈ univ.filter (fun v => N.π v = Y), f v ≤ ∑ i, cn N L M₀ M₁ P₀ Y i * c i := by
  rw [sum_ki (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀)]
  refine sum_le_sum fun i _ => ?_
  rw [cn, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v hv => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hv
  rw [← h2]; exact h v (mem_filter.1 h1).2

lemma sum_ki_ge (Y : N.P) (f : V → ℚ) (c : Fin 5 → ℚ)
    (h : ∀ v, N.π v = Y → c (kd tr bag L M₀ M₁ P₀ v) ≤ f v) :
    ∑ i, cn N L M₀ M₁ P₀ Y i * c i ≤ ∑ v ∈ univ.filter (fun v => N.π v = Y), f v := by
  have := sum_ki_le (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y (fun v => -f v) (fun i => -c i)
    fun v hv => neg_le_neg (h v hv)
  simp only [sum_neg_distrib, mul_neg] at this
  linarith

/-- Points of a part, by the bags. -/
lemma card_pts (Y : N.P) (X : Finset P) : ((pts N Y ∩ X).card : ℚ) =
    ∑ v ∈ univ.filter (fun v => N.π v = Y), ((fb bag v ∩ X).card : ℚ) := by
  have h : pts N Y ∩ X = (univ.filter fun v => N.π v = Y).biUnion fun v => fb bag v ∩ X := by
    ext p
    simp only [mem_inter, mem_pts, pa, mem_biUnion, mem_filter, mem_univ, true_and, mem_fb]
    exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, by rintro ⟨v, h, rfl, h'⟩; exact ⟨h, h'⟩⟩
  rw [h, card_biUnion]
  · push_cast; rfl
  · intro v _ w _ hvw
    exact disjoint_left.2 fun p h1 h2 => hvw
      ((mem_fb.1 (mem_inter.1 h1).1).symm.trans (mem_fb.1 (mem_inter.1 h2).1))

lemma sum_pts (Y : N.P) (f : P → ℚ) : ∑ p ∈ pts N Y, f p =
    ∑ v ∈ univ.filter (fun v => N.π v = Y), ∑ p ∈ fb bag v, f p := by
  have h : pts N Y = (univ.filter fun v => N.π v = Y).biUnion fun v => fb bag v := by
    ext p
    simp only [mem_pts, pa, mem_biUnion, mem_filter, mem_univ, true_and, mem_fb]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨v, h, rfl⟩; exact h⟩
  rw [h, sum_biUnion]
  intro v _ w _ hvw
  exact disjoint_left.2 fun p h1 h2 => hvw ((mem_fb.1 h1).symm.trans (mem_fb.1 h2))

/-- What the kinds mean. -/
lemma Sy.kind (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) (v : V) :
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

end ReflFine
