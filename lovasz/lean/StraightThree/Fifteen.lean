import StraightThree.Pick

/-! If `m = 3`, there is no ring, and the free hexagons at all three pairs have the same other points,
then there are no more points, and their number is odd (`STRAIGHT_THREE.md`, section 5). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G]

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

/-- Positions of the pairs count modulo `m`. -/
lemma co_mod {i j : ℤ} (h : s ^ (j - i) ∈ Subgroup.zpowers z) (y : G) : Co D (s ^ i * y) (s ^ j * y) := by
  have e : s ^ j * y = s ^ (j - i) * (s ^ i * y) := by
    rw [← mul_assoc, ← zpow_add, sub_add_cancel]
  rw [e]; exact g.co_N h

lemma out_mod {i j : ℤ} (h : s ^ (j - i) ∈ Subgroup.zpowers z) {x : G} (hx : Out D a b s i x) :
    Out D a b s j x := by
  obtain ⟨v, h1, h2, h3⟩ := hx
  exact ⟨v, h1, h2.imp (fun h2 => (g.co_mod h a).symm.trans h2) fun h2 => (g.co_mod h b).symm.trans h2, h3⟩

lemma pow_dvd {i : ℤ} (h : (m : ℤ) ∣ i) : s ^ i ∈ Subgroup.zpowers z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, by change z ^ k = _; rw [zpow_mul, zpow_natCast, g.hz]⟩

/-- The points of a hexagon that is not free are `D` and neighbours of `D`. -/
lemma of_not_fre {x : G} (h : ¬ Fre D a b x) : x ∈ D ∨ IsR D a s x ∨ IsR D b s x := by
  by_contra hcon
  push Not at hcon
  exact h (g.fre_of hcon.1 hcon.2.1 hcon.2.2)

lemma fre_iff {x y : G} (hy : y = a ∨ y = b) : Fre D a b (x * y) ↔ Fre D a b x := by
  rcases hy with rfl | rfl
  · exact ⟨fun h => by have := g.fre_a h; rwa [g.aa] at this, g.fre_a⟩
  · exact ⟨fun h => by have := g.fre_b h; rwa [g.bb] at this, g.fre_b⟩

lemma co_letter {x y : G} {u : G} (hu : u ∈ Subgroup.zpowers z) : Co D (x * y) (x * u * y) := by
  obtain ⟨u', hu', h⟩ := g.zx' x hu
  rw [h, mul_assoc]; exact g.co_N hu'

lemma letter_or' {y y' : G} (hy : y = a ∨ y = b) (hy' : y' = a ∨ y' = b) (hne : y ≠ y') :
    y = a ∧ y' = b ∨ y = b ∧ y' = a := by
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
  exacts [absurd rfl hne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hne]

end Geo

namespace Geo
variable {a b c t s z : G} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z 3 D χ)
include g

/-- From a point that is on a free hexagon with each of the three pairs, every step leads to a neighbour
of `D` or to another such point. -/
lemma out_step (h : ¬ RSe D a b s) (hO : ∀ i j : ℤ, ∀ x, Out D a b s i x → Out D a b s j x) {x : G}
    (hx0 : Out D a b s 0 x) {y : G} (hy : y = a ∨ y = b) : IsR D a s (x * y) ∨ IsR D b s (x * y) ∨ Out D a b s 0 (x * y) := by
  have hx : ∀ j : ℤ, Out D a b s j x := fun j => hO 0 j x hx0
  -- it is enough to do this on one side
  obtain ⟨x', y', hχ, hxx, hy', hxy, -⟩ := g.even_rep x hy
  have red : (IsR D a s (x' * y') ∨ IsR D b s (x' * y') ∨ Out D a b s 0 (x' * y')) →
      IsR D a s (x * y) ∨ IsR D b s (x * y) ∨ Out D a b s 0 (x * y) := by
    rintro (h1 | h1 | ⟨v, h1, h2, e, he, h3⟩)
    exacts [Or.inl ((g.isR_co hxy).2 h1), Or.inr (Or.inl ((g.swap.isR_co hxy).2 h1)),
      Or.inr (Or.inr ⟨v, h1, h2, e, he, h3.trans hxy.symm⟩)]
  refine red ?_
  -- one vertex of the point for each pair
  have hw : ∀ j : ℤ, ∃ w e, χ w = 0 ∧ Co D x' w ∧ Fre D a b w ∧ (e = a ∨ e = b) ∧
      (Co D (s ^ j * a) (w * e) ∨ Co D (s ^ j * b) (w * e)) := by
    intro j
    obtain ⟨v, hF, hv, e, he, hvx⟩ := hx j
    obtain ⟨w, e', h1, h2, h3, h4, h5⟩ := g.even_rep (v * e) he
    have hee : e * e = 1 := by rcases he with rfl | rfl; exacts [g.a2, g.b2]
    rw [mul_assoc, hee, mul_one] at h4
    exact ⟨w, e', h1, (hxx.symm.trans hvx.symm).trans h2, h5 ((g.fre_iff he).2 hF), h3,
      hv.imp (·.trans h4) (·.trans h4)⟩
  choose w e h1 h2 h3 h4 h5 using hw
  have hk : ∀ j, ∃ k : ℤ, x'⁻¹ * w j = s ^ k := fun j =>
    g.dih0 (h2 j) (by rw [g.χm, g.χi, hχ, h1, add_zero])
  choose k hk using hk
  have hwk : ∀ j, w j = x' * s ^ k j := fun j => by rw [← hk, mul_inv_cancel_left]
  have hRS : ∀ j, IsR D a s (w j * e j) ∨ IsR D b s (w j * e j) := fun j =>
    (h5 j).imp (fun h => ⟨j, h⟩) fun h => ⟨j, h⟩
  -- different pairs have different hexagons
  have hne : ∀ i j : ℤ, ¬ (3 : ℤ) ∣ j - i → ¬ (3 : ℤ) ∣ k j - k i := by
    intro i j hij hd
    have hu : s ^ (k j - k i) ∈ Subgroup.zpowers z := g.pow_dvd (by exact_mod_cast hd)
    have e1 : w j = w i * s ^ (k j - k i) := by
      rw [hwk, hwk i, mul_assoc, ← zpow_add, add_sub_cancel]
    have h6 : ∀ y, Co D (w i * y) (w j * y) := fun y => by rw [e1]; exact g.co_letter hu
    by_cases hee : e i = e j
    · have h7 := h6 (e j)
      have h8 := h5 i
      rw [hee] at h8
      rcases h8 with h8 | h8 <;> rcases h5 j with h9 | h9
      · exact hij (g.sa_co ((h8.trans h7).trans h9.symm))
      · exact g.not_RS ⟨i, h8.trans h7⟩ ⟨j, h9⟩
      · exact g.not_RS ⟨j, h9⟩ ⟨i, h8.trans h7⟩
      · exact hij (g.swap.sa_co ((h8.trans h7).trans h9.symm))
    · have hyy := g.letter_or' (h4 i) (h4 j) hee
      have h7 := (g.third (w i) hyy).trans (h6 (e j))
      have h8 := g.outer h ((g.fre_iff (h4 i)).2 (h3 i)) (hRS i) (h4 j)
      rcases hRS j with h9 | h9
      · exact h8.1 ((g.isR_co h7).2 h9)
      · exact h8.2 ((g.swap.isR_co h7).2 h9)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (3 : ℤ) ∣ k j := by
    have h01 := hne 0 1 (by omega)
    have h02 := hne 0 2 (by omega)
    have h12 := hne 1 2 (by omega)
    by_contra hcon
    push Not at hcon
    have := hcon 0; have := hcon 1; have := hcon 2
    omega
  have hu : s ^ k j ∈ Subgroup.zpowers z := g.pow_dvd (by exact_mod_cast hj)
  have h6 : Co D (w j * y') (x' * y') := by
    rw [hwk]; exact (g.co_letter hu).symm
  by_cases hee : e j = y'
  · rw [← hee] at h6 ⊢
    rcases hRS j with h7 | h7
    exacts [Or.inl ((g.isR_co h6).1 h7), Or.inr (Or.inl ((g.swap.isR_co h6).1 h7))]
  · have hyy := g.letter_or' (h4 j) hy' hee
    have h8 : Out D a b s j (x' * y') :=
      ⟨w j * e j, (g.fre_iff (h4 j)).2 (h3 j), h5 j, y', hy', (g.third (w j) hyy).trans h6⟩
    exact Or.inr (Or.inr (hO j 0 _ h8))

/-- **If the other points are the same for all three pairs**, then there are no more points, and `t` fixes
only the point `D`. -/
lemma fix_of_out (h : ¬ RSe D a b s) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hO : ∀ i j : Fin 3, ∀ x, Out D a b s ((i : ℕ) : ℤ) x → Out D a b s ((j : ℕ) : ℤ) x) {x : G}
    (hx : Co D (t * x) x) : x ∈ D := by
  have hO' : ∀ i j : ℤ, ∀ x, Out D a b s i x → Out D a b s j x := by
    intro i j x hx
    have h0 : ∀ i : ℤ, ∃ i₀ : Fin 3, (3 : ℤ) ∣ i - ((i₀ : ℕ) : ℤ) := fun i =>
      ⟨⟨(i % 3).toNat, by omega⟩, by dsimp only; omega⟩
    obtain ⟨i₀, hi₀⟩ := h0 i
    obtain ⟨j₀, hj₀⟩ := h0 j
    refine g.out_mod (g.pow_dvd (by exact_mod_cast hj₀)) (hO i₀ j₀ x (g.out_mod (g.pow_dvd ?_) hx))
    have : ((i₀ : ℕ) : ℤ) - i = -(i - ((i₀ : ℕ) : ℤ)) := by ring
    rw [this]; exact (dvd_neg.2 (by exact_mod_cast hi₀))
  let S : G → Prop := fun x => x ∈ D ∨ IsR D a s x ∨ IsR D b s x ∨ Out D a b s 0 x
  have hnf : ∀ x, ¬ Fre D a b x → S x := fun x hx => by
    rcases g.of_not_fre hx with h1 | h1 | h1
    exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h1))]
  have step : ∀ x, S x → ∀ y, (y = a ∨ y = b) → S (x * y) := by
    intro x hSx y hy
    by_cases hF : Fre D a b x
    swap
    · exact hnf _ fun h1 => hF ((g.fre_iff hy).1 h1)
    rcases hSx with h1 | ⟨j, h1⟩ | ⟨j, h1⟩ | h1
    · exact absurd h1 hF.1
    · exact Or.inr (Or.inr (Or.inr (hO' j 0 _ ⟨x, hF, Or.inl h1, y, hy, Co.refl _⟩)))
    · exact Or.inr (Or.inr (Or.inr (hO' j 0 _ ⟨x, hF, Or.inr h1, y, hy, Co.refl _⟩)))
    · exact Or.inr (g.out_step h hO' h1 hy)
  have stepc : ∀ x, S x → S (x * c) := by
    rintro x (h1 | h1 | h1 | ⟨v, h1, h2, e, he, h3⟩)
    · exact Or.inl (D.mul_mem h1 g.cD)
    · exact Or.inr (Or.inl ((g.isR_co (Co.of_mem x g.cD)).1 h1))
    · exact Or.inr (Or.inr (Or.inl ((g.swap.isR_co (Co.of_mem x g.cD)).1 h1)))
    · exact Or.inr (Or.inr (Or.inr ⟨v, h1, h2, e, he, h3.trans (Co.of_mem x g.cD)⟩))
  have step' : ∀ x, S x → ∀ y ∈ ({a, b, c} : Set G), S (x * y) := by
    rintro x hSx y (rfl | rfl | rfl)
    exacts [step x hSx _ (Or.inl rfl), step x hSx _ (Or.inr rfl), stepc x hSx]
  have hi : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl | rfl)
    exacts [g.ia, g.ib, g.ic]
  have hall : ∀ x, S x := by
    intro x
    have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    induction hx using Subgroup.closure_induction_right with
    | one => exact Or.inl D.one_mem
    | mul_right x _ y hy ih => exact step' x ih y hy
    | mul_inv_cancel x _ y hy ih => rw [hi y hy]; exact step' x ih y hy
  have hta : ∀ {y : G}, Co D (s ^ (0 : ℤ) * a) y → Co D (s ^ (0 : ℤ) * b) (t * y) := fun {y} hy => by
    have h1 := hy.left t
    rw [zpow_zero, one_mul] at h1 ⊢
    rw [g.ta', ← g.bt'] at h1
    exact (g.co_t b).trans h1
  have htb : ∀ {y : G}, Co D (s ^ (0 : ℤ) * b) y → Co D (s ^ (0 : ℤ) * a) (t * y) := fun {y} hy => by
    have h1 := hy.left t
    rw [zpow_zero, one_mul] at h1 ⊢
    rw [g.tb', ← g.at'] at h1
    exact (g.co_t a).trans h1
  rcases hall x with h1 | ⟨j, h1⟩ | ⟨j, h1⟩ | ⟨v, hF, h1, e, he, h2⟩
  · exact h1
  · refine (g.not_RS ⟨j, h1⟩ ⟨-j, ?_⟩).elim
    have h2 := (h1.left t).trans hx
    rw [← mul_assoc, g.tsj, mul_assoc, g.ta', ← g.bt', ← mul_assoc, ← zpow_neg] at h2
    exact (g.co_t _).trans h2
  · refine (g.not_RS ⟨-j, ?_⟩ ⟨j, h1⟩).elim
    have h2 := (h1.left t).trans hx
    rw [← mul_assoc, g.tsj, mul_assoc, g.tb', ← g.at', ← mul_assoc, ← zpow_neg] at h2
    exact (g.co_t _).trans h2
  · exfalso
    have hF' : Fre D a b (t * v) := (g.fre_left g.tD).2 hF
    have h3 : Co D (v * e) (t * v * e) := (h2.trans hx.symm).trans (by
      rw [mul_assoc]; exact (h2.left t).symm)
    rcases h1 with h1 | h1
    · exact g.ring_RS h hF hF' h1 (hta h1) he he h3
    · exact g.ring_RS h hF' hF (htb h1) h1 he he h3.symm

/-- **Three separate hexagons.** If `m = 3` and there is no ring, then there is a free hexagon for each pair
such that no two of them have a common point, or the number of points is odd. -/
theorem pick_three (h : ¬ RSe D a b s) (hgen : Subgroup.closure {a, b, c} = ⊤) :
    (∃ w, Pick D a b s 3 w) ∨ ∀ x, Co D (t * x) x → x ∈ D :=
  (g.pick_or (by omega) h).imp_right fun hO _ hx => g.fix_of_out h hgen hO hx

end Geo

end Straight
