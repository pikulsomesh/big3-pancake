import StraightOdd.System

/-! Three hexagons at every point: the count (`STRAIGHT_THREE.md`, section 2). The free hexagons are
triples of vertices of weight one or two. We look at a partition of the vertices and at blocks of triples. -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open StraightOdd (cf Wt cf_compl Wt_compl)
open ExplodeSharp (pw)
open Classical

/-- The free triples if every point is on three hexagons, and no three points are joined by three
different hexagons. A vertex of weight one is on three triples, a vertex of weight two on four. -/
structure Sys3 {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) : Prop where
  card3 : ∀ t, (τ t).card = 3
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card = w x + 2
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 1
  two : pw w univ = 3
  big : 7 ≤ Fintype.card V
  cut : ∀ A : Finset V, 3 ≤ Wt w A → 2 ≤ Wt w Aᶜ → 6 ≤ cf τ A + pw w A

section Defs
variable {V T P I : Type u} [Fintype V] [Fintype T] [Fintype P] [Fintype I] (τ : T → Finset V)
  (π : V → P) (b : T → I)

/-- The triple meets three parts. -/
def In3 (t : T) : Prop := ((τ t).image π).card = 3

/-- The triples of a block. -/
noncomputable def TB (i : I) : Finset T := univ.filter fun t => In3 τ π t ∧ b t = i

/-- The parts on the triples of a block. -/
noncomputable def PB (i : I) : Finset P := (TB τ π b i).biUnion fun t => (τ t).image π

/-- The number of vertices of a triple in a part. -/
noncomputable def F (t : T) (Y : P) : ℕ := ((τ t).filter fun x => π x = Y).card

noncomputable def kY (Y : P) : ℕ := (univ.filter fun x => π x = Y).card
noncomputable def pY (w : V → ℕ) (Y : P) : ℕ := (univ.filter fun x => π x = Y ∧ w x = 2).card
noncomputable def eY (Y : P) : ℕ := (univ.filter fun t => F τ π t Y = 3).card
noncomputable def lY (Y : P) : ℕ := (univ.filter fun t => F τ π t Y = 2).card
noncomputable def iY (Y : P) : ℕ := (univ.filter fun t => F τ π t Y = 1 ∧ ¬ In3 τ π t).card
noncomputable def sY (Y : P) : ℕ := (univ.filter fun t => F τ π t Y = 1 ∧ In3 τ π t).card
/-- The triples of a block at a part. -/
noncomputable def tY (i : I) (Y : P) : ℕ := ((TB τ π b i).filter fun t => Y ∈ (τ t).image π).card
/-- What a part pays to a block. -/
noncomputable def mY (w : V → ℕ) (i : I) (Y : P) : ℕ :=
  min (tY τ π b i Y) (lY τ π Y + iY τ π Y + sY τ π Y + pY π w Y - tY τ π b i Y)
/-- The number of blocks at a part. -/
noncomputable def rY (Y : P) : ℕ := (univ.filter fun i => Y ∈ PB τ π b i).card

end Defs

section
variable {V T P I : Type u} [Fintype V] [Fintype T] [Fintype P] [Fintype I] {τ : T → Finset V}
  {π : V → P} {b : T → I} {w : V → ℕ}

lemma F_pos {t : T} {Y : P} : 0 < F τ π t Y ↔ Y ∈ (τ t).image π := by
  rw [F, card_pos, mem_image]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, mem_filter.1 hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_filter.2 hx⟩⟩

lemma F_in3 {t : T} (h3 : (τ t).card = 3) (h : In3 τ π t) (Y : P) :
    F τ π t Y = if Y ∈ (τ t).image π then 1 else 0 := by
  have hinj : Set.InjOn π (τ t) := card_image_iff.1 (h.trans h3.symm)
  split_ifs with hY
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hY
    rw [F, card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hinj h.1 hx h.2, fun h => by rw [h]; exact ⟨hx, rfl⟩⟩
  · exact Nat.eq_zero_of_not_pos fun h => hY (F_pos.1 h)

lemma sum_F (t : T) : ∑ Y, F τ π t Y = (τ t).card := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]; rfl

lemma mem_TB {i : I} {t : T} : t ∈ TB τ π b i ↔ In3 τ π t ∧ b t = i := by simp [TB]

lemma mem_PB {i : I} {Y : P} : Y ∈ PB τ π b i ↔ ∃ t ∈ TB τ π b i, Y ∈ (τ t).image π := mem_biUnion

lemma tY_pos {i : I} {Y : P} : 0 < tY τ π b i Y ↔ Y ∈ PB τ π b i := by
  rw [tY, card_pos, mem_PB]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, mem_filter.1 ht⟩, fun ⟨t, ht⟩ => ⟨t, mem_filter.2 ht⟩⟩

lemma tY_zero {i : I} {Y : P} (h : Y ∉ PB τ π b i) : tY τ π b i Y = 0 :=
  Nat.eq_zero_of_not_pos fun h' => h (tY_pos.1 h')

/-- The blocks divide the triples that meet three parts. -/
lemma sum_tY (h3 : ∀ t, (τ t).card = 3) (Y : P) : ∑ i, tY τ π b i Y = sY τ π Y := by
  rw [sY, card_eq_sum_card_fiberwise (f := b) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [tY]
  congr 1
  ext t
  simp only [mem_filter, mem_TB, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨⟨by rw [F_in3 (h3 t) h1, ite_eq_left h], h1⟩, h2⟩
  · rintro ⟨⟨h, h1⟩, h2⟩
    exact ⟨⟨h1, h2⟩, F_pos.1 (by omega)⟩

/-- The degrees of a part. -/
lemma deg_part (H : Sys3 τ w) (Y : P) :
    3 * kY π Y + pY π w Y = 3 * eY τ π Y + 2 * lY τ π Y + iY τ π Y + sY τ π Y := by
  have h1 : ∑ x ∈ univ.filter (fun x => π x = Y), (univ.filter fun t => x ∈ τ t).card = ∑ t, F τ π t Y := by
    simp only [card_filter, F]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext x; simp [and_comm]
  have h2 : ∑ x ∈ univ.filter (fun x => π x = Y), (univ.filter fun t => x ∈ τ t).card =
      3 * kY π Y + pY π w Y := by
    rw [kY, pY, card_eq_sum_ones, mul_sum, ← filter_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [H.deg x]
    rcases H.w12 x with h | h <;> simp [h]
  rw [← h2, h1, eY, lY, iY, sY, card_filter, card_filter, card_filter, card_filter, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h4 : F τ π t Y ≤ 3 := H.card3 t ▸ card_le_card (filter_subset _ _)
  interval_cases F τ π t Y <;> by_cases h : In3 τ π t <;> simp [h]

/-- Every triple gives three units. -/
lemma sum_units (h3 : ∀ t, (τ t).card = 3) :
    ∑ Y, (3 * eY τ π Y + lY τ π Y + 2 * iY τ π Y + sY τ π Y) = 3 * Fintype.card T := by
  have h1 : ∀ Y, 3 * eY τ π Y + lY τ π Y + 2 * iY τ π Y + sY τ π Y =
      ∑ t, (3 * (if F τ π t Y = 3 then 1 else 0) + (if F τ π t Y = 2 then 1 else 0) +
        2 * (if F τ π t Y = 1 ∧ ¬ In3 τ π t then 1 else 0) + if F τ π t Y = 1 ∧ In3 τ π t then 1 else 0) := by
    intro Y
    rw [eY, lY, iY, sY, card_filter, card_filter, card_filter, card_filter, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  rw [sum_congr rfl fun Y _ => h1 Y, sum_comm, ← card_univ, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hsum := sum_F (π := π) (τ := τ) t
  rw [h3 t] at hsum
  by_cases hI : In3 τ π t
  · rw [mul_one]
    refine Eq.trans (sum_congr rfl fun Y _ => ?_) hsum
    have := F_in3 (h3 t) hI Y
    split_ifs at this <;> simp [this, hI]
  · -- one or two parts
    obtain ⟨Y, hY⟩ : ∃ Y, 2 ≤ F τ π t Y := by
      by_contra h
      push Not at h
      refine hI ((card_image_iff.2 fun x hx y hy hxy => ?_).trans (h3 t))
      have h2 := h (π x)
      have h4 : 1 < F τ π t (π x) ∨ x = y := by
        by_cases e : x = y
        · exact Or.inr e
        · exact Or.inl (one_lt_card.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩, y, mem_filter.2 ⟨hy, hxy.symm⟩, e⟩)
      exact h4.resolve_left (by omega)
    have hle : ∀ Z, F τ π t Z ≤ 3 := fun Z => h3 t ▸ card_le_card (filter_subset _ _)
    rw [← add_sum_erase _ _ (mem_univ Y)] at hsum ⊢
    have h5 : ∀ Z ∈ univ.erase Y, F τ π t Z ≤ 1 := fun Z hZ => by
      have := single_le_sum (f := fun Z => F τ π t Z) (fun _ _ => Nat.zero_le _) hZ
      change F τ π t Z ≤ _ at this
      omega
    have h6 : ∑ Z ∈ univ.erase Y, (3 * (if F τ π t Z = 3 then 1 else 0) + (if F τ π t Z = 2 then 1 else 0) +
        2 * (if F τ π t Z = 1 ∧ ¬ In3 τ π t then 1 else 0) + if F τ π t Z = 1 ∧ In3 τ π t then 1 else 0) =
        2 * ∑ Z ∈ univ.erase Y, F τ π t Z := by
      rw [mul_sum]
      refine sum_congr rfl fun Z hZ => ?_
      have := h5 Z hZ
      interval_cases F τ π t Z <;> simp [hI]
    rw [h6]
    have h7 := hle Y
    rcases (by omega : F τ π t Y = 2 ∨ F τ π t Y = 3) with h | h
    · have h8 : ∑ Z ∈ univ.erase Y, F τ π t Z = 1 := by omega
      rw [h8, h]; simp
    · have h8 : ∑ Z ∈ univ.erase Y, F τ π t Z = 0 := by omega
      rw [h8, h]; simp

/-- The number of triples. -/
lemma card_T (H : Sys3 τ w) : Fintype.card T = Fintype.card V + 1 := by
  have h1 : ∑ x, (univ.filter fun t => x ∈ τ t).card = ∑ t, (τ t).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter]; congr 1; ext x; simp
  have h2 : ∑ x, (univ.filter fun t => x ∈ τ t).card = 3 * Fintype.card V + 3 := by
    have h3 := H.two
    rw [pw, card_filter] at h3
    have h5 : ∀ x, (univ.filter fun t => x ∈ τ t).card = 3 + if w x = 2 then 1 else 0 := fun x => by
      rw [H.deg x]
      rcases H.w12 x with h | h <;> simp [h]
    rw [sum_congr rfl fun x _ => h5 x, sum_add_distrib, h3, sum_const, card_univ, smul_eq_mul, mul_comm]
  have h4 : ∑ t, (τ t).card = 3 * Fintype.card T := by
    rw [sum_congr rfl fun t _ => H.card3 t, sum_const, card_univ, smul_eq_mul, mul_comm]
  omega

/-- Two vertices are on at most one triple, so a part with `k` vertices has at most `k(k-1)/2` triples
with two vertices in it. -/
lemma two_l (H : Sys3 τ w) (Y : P) : 2 * lY τ π Y ≤ kY π Y * (kY π Y - 1) := by
  have h1 : 2 * lY τ π Y ≤ ∑ q ∈ (univ.filter fun x => π x = Y).offDiag,
      (univ.filter fun t => q.1 ∈ τ t ∧ q.2 ∈ τ t).card := by
    simp only [card_filter]
    rw [sum_comm, lY, card_filter, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← card_filter]
    by_cases h : F τ π t Y = 2
    · rw [ite_eq_left h]
      have h2 : ((τ t).filter fun x => π x = Y).offDiag.card = 2 := by
        rw [offDiag_card]; change F τ π t Y * F τ π t Y - F τ π t Y = 2; rw [h]
      rw [mul_one, ← h2]
      refine card_le_card fun ⟨p, q⟩ hpq => ?_
      simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hpq ⊢
      tauto
    · rw [ite_eq_right h]; exact Nat.zero_le _
  refine h1.trans ((sum_le_card_nsmul _ _ 1 fun q hq => H.cod _ _ (mem_offDiag.1 hq).2.2).trans ?_)
  rw [offDiag_card, smul_eq_mul, mul_one, kY, Nat.mul_sub, mul_one]

end

end StraightThree
