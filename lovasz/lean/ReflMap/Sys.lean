import HardCase.EvenCriterion
import Explode.Count

/-! Lines with three points, and bags of points: a bag is one point, or two points of `M₀` or of `M₁`,
perhaps with a third one in `M₀ ∩ M₁`, or the set `C`. The hypotheses are those of the 2-factor of a
closed curve through two points `P₀`, `P₁` on two common hexagons. -/

namespace ReflMap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]

/-- the lines at a point -/
noncomputable def At (tr : T → Finset P) (p : P) : Finset T := univ.filter fun t => p ∈ tr t

/-- a line with three different bags -/
def Us (tr : T → Finset P) (bag : P → V) (t : T) : Prop :=
  ∀ p ∈ tr t, ∀ q ∈ tr t, bag p = bag q → p = q

/-- the lines at `p` that are not usable -/
noncomputable def un (tr : T → Finset P) (bag : P → V) (p : P) : ℕ :=
  ((At tr p).filter fun t => ¬ Us tr bag t).card

/-- the lines at `p` with another point of its bag -/
noncomputable def mates (tr : T → Finset P) (bag : P → V) (p : P) : ℕ :=
  ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ bag q = bag p).card

/-- the lines at `p` whose two other points are in one bag, which is not the bag of `p` -/
noncomputable def ovr (tr : T → Finset P) (bag : P → V) (p : P) : ℕ :=
  ((At tr p).filter fun t => ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ bag q = bag q' ∧ bag q ≠ bag p).card

/-- the lines at `p` with another point in `X` -/
noncomputable def lnk (tr : T → Finset P) (X : Finset P) (p : P) : ℕ :=
  ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ X).card

structure Sys (tr : T → Finset P) (bag : P → V) (C M₀ M₁ : Finset P) (P₀ P₁ : P) (m L : ℕ) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (At tr p).card = m
  two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2
  surj : Function.Surjective bag
  h0 : P₀ ∈ C
  h1 : P₁ ∈ C
  h01 : P₀ ≠ P₁
  C4 : C.card ≤ 4
  bagC : ∀ p ∈ C, ∀ q, bag q = bag p ↔ q ∈ C
  dis : ∀ p ∈ C, p ∉ M₀ ∧ p ∉ M₁
  sg : ∀ p q, p ∉ C → p ∉ M₀ → p ∉ M₁ → bag q = bag p → q = p
  bagW : ∀ p, p ∈ M₀ ∪ M₁ → ((univ.filter fun q => bag q = bag p) \ (M₀ ∩ M₁)).card = 2
  bagJ : ∀ p ∈ M₀ ∩ M₁, ∀ q ∈ M₀ ∩ M₁, bag p = bag q → p = q
  cJ : (M₀ ∩ M₁).card ≤ L
  nr₀ : ∀ p ∈ M₀, lnk tr M₀ p ≤ 2 * L
  nr₁ : ∀ p ∈ M₁, lnk tr M₁ p ≤ 2 * L
  mt : ∀ p ∈ M₀ ∪ M₁, p ∉ M₀ ∩ M₁ → 2 ≤ mates tr bag p
  ov : ∀ p, 2 * ovr tr bag p ≤ m + 8 * L + 8
  tot : 2 * ∑ p ∈ Cᶜ, ovr tr bag p ≤ M₀.card + M₁.card + 4 * L + 24
  pole : 2 * (un tr bag P₀ + un tr bag P₁) ≤ M₀.card + M₁.card + 12 * L + 24
  pole' : M₀.card + M₁.card ≤ 2 * (un tr bag P₀ + un tr bag P₁)
  low : ∀ p ∈ C, p ≠ P₀ → p ≠ P₁ → lnk tr (M₀ ∪ M₁) p ≤ 4 * L
  cM : M₀.card + M₁.card + 2 ≤ 2 * m
  cut : ∀ A : Finset P, m ≤ 3 * A.card → m ≤ 3 * Aᶜ.card → m * m ≤ 9 * (univ.filter fun t =>
    (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card
  m8 : 800 ≤ m
  mL : 8 * (L * L) + 192 * L + 352 ≤ m

variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

lemma mem_At {p : P} {t : T} : t ∈ At tr p ↔ p ∈ tr t := by simp [At]

/-- The lines at `p` with another point in `X`, by the points of `X`. -/
lemma Sys.lnk_le (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) (X : Finset P) (p : P) :
    lnk tr X p ≤ 2 * (X.erase p).card := by
  have h : ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ X) ⊆
      (X.erase p).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
    intro t ht
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨q, mem_erase.2 ⟨h3, h4⟩, mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2⟩⟩
  refine (card_le_card h).trans ?_
  rw [mul_comm]
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q hq => H.two _ _ (ne_of_mem_erase hq).symm)

lemma lnk_union (X Y : Finset P) (p : P) : lnk tr (X ∪ Y) p ≤ lnk tr X p + lnk tr Y p := by
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
  rcases mem_union.1 h4 with h4 | h4
  exacts [mem_union_left _ (mem_filter.2 ⟨h1, q, h2, h3, h4⟩),
    mem_union_right _ (mem_filter.2 ⟨h1, q, h2, h3, h4⟩)]

lemma lnk_mono {X Y : Finset P} (h : X ⊆ Y) (p : P) : lnk tr X p ≤ lnk tr Y p :=
  card_le_card fun t ht => by
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, q, h2, h3, h h4⟩

/-- The lines that are not usable are of two kinds. -/
lemma un_eq (p : P) (h3 : ∀ t, (tr t).card = 3) : un tr bag p = mates tr bag p + ovr tr bag p := by
  rw [un, mates, ovr, ← card_union_of_disjoint]
  · congr 1
    ext t
    simp only [mem_filter, mem_union, mem_At, ← and_or_left, and_congr_right_iff]
    intro hp
    constructor
    · intro h
      unfold Us at h; push Not at h
      obtain ⟨q, hq, q', hq', e, hne⟩ := h
      by_cases h1 : bag q = bag p
      · left
        by_cases h2 : q = p
        · exact ⟨q', hq', fun h => hne (h2.trans h.symm), e.symm.trans h1⟩
        · exact ⟨q, hq, h2, h1⟩
      · exact Or.inr ⟨q, hq, q', hq', hne, e, h1⟩
    · rintro (⟨q, hq, h1, h2⟩ | ⟨q, hq, q', hq', hne, e, -⟩) h
      · exact h1 (h q hq p hp h2)
      · exact hne (h q hq q' hq' e)
  · refine disjoint_left.2 fun t h h' => ?_
    obtain ⟨h1, q, hq, n1, e1⟩ := mem_filter.1 h
    obtain ⟨-, x, hx, y, hy, n2, e2, n3⟩ := mem_filter.1 h'
    have h4 : ({p, q, x, y} : Finset P).card ≤ 3 := by
      rw [← h3 t]
      refine card_le_card ?_
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [mem_At.1 h1, hq, hx, hy]
    have h5 : ({p, q, x, y} : Finset P).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair n2]
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨by rintro rfl; exact n3 e1, by rintro rfl; exact n3 (e2.trans e1)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨n1.symm, by rintro rfl; exact n3 rfl, by rintro rfl; exact n3 e2⟩
    omega

/-! ### The partition -/

/-- the hexagons of the count -/
abbrev TU (tr : T → Finset P) (bag : P → V) : Type u := {t : T // Us tr bag t}

noncomputable def ta (tr : T → Finset P) (bag : P → V) (t : TU tr bag) : Finset V := (tr t.1).image bag

lemma ta_card (h3 : ∀ t, (tr t).card = 3) (t : TU tr bag) : (ta tr bag t).card = 3 := by
  rw [ta, card_image_of_injOn, h3]
  exact fun p hp q hq h => t.2 p hp q hq h

variable (N : Normal (ta tr bag))

/-- the part of a point -/
def pa (p : P) : N.P := N.π (bag p)

/-- the points of a part -/
noncomputable def pts (Y : N.P) : Finset P := univ.filter fun p => pa N p = Y

/-- the usable lines at a point -/
noncomputable def Lu (tr : T → Finset P) (bag : P → V) (p : P) : Finset (TU tr bag) :=
  univ.filter fun t => p ∈ tr t.1

lemma mem_pts {Y : N.P} {p : P} : p ∈ pts N Y ↔ pa N p = Y := by simp [pts]

lemma card_Lu (p : P) : (Lu tr bag p).card + un tr bag p = (At tr p).card := by
  have h : (Lu tr bag p).card = ((At tr p).filter fun t => Us tr bag t).card := by
    refine card_bij (fun t _ => t.1) (fun t ht => ?_) (fun t _ t' _ h => Subtype.ext h) fun t ht => ?_
    · exact mem_filter.2 ⟨mem_At.2 (mem_filter.1 ht).2, t.2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      exact ⟨⟨t, h2⟩, mem_filter.2 ⟨mem_univ _, mem_At.1 h1⟩, rfl⟩
  rw [h, un, card_filter_add_card_filter_not]

lemma ct_eq (Y : N.P) (t : TU tr bag) : ct N Y t = ((tr t.1).filter fun p => pa N p = Y).card := by
  rw [ct, ta, filter_image, card_image_of_injOn]
  · rfl
  · exact fun p hp q hq h => t.2 p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 h

/-- Double counting with weights. -/
lemma dc (Y : N.P) (φ : TU tr bag → ℚ) :
    ∑ t, (ct N Y t : ℚ) * φ t = ∑ p ∈ pts N Y, ∑ t ∈ Lu tr bag p, φ t := by
  have h1 : ∀ t : TU tr bag, (ct N Y t : ℚ) * φ t = ∑ p ∈ pts N Y, if p ∈ tr t.1 then φ t else 0 := by
    intro t
    rw [ct_eq, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext p; simp [pts, and_comm]
  simp only [h1, Lu, sum_filter]
  exact sum_comm

lemma im_eq (t : TU tr bag) : im N t = (tr t.1).image (pa N) := by
  rw [im, ta, image_image]; rfl

end ReflMap
