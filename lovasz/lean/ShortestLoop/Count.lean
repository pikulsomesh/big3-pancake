import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Counting the values of a quadratic form over the field with two elements (the Arf invariant
argument). -/

open Finset

namespace ShortestLoop

/-- The sign of a bit. -/
def sg (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

lemma sg_add : ∀ s t : ZMod 2, sg (s + t) = sg s * sg t := by decide

variable {H : Type*} [AddCommGroup H] [Fintype H] {q : H → ZMod 2} {B : H → H → ZMod 2}

lemma sum_sg_sq (hq : ∀ x y, q (x + y) = q x + q y + B x y)
    (hB : ∀ x x' y, B (x + x') y = B x y + B x' y) (hn : ∀ y, (∀ x, B x y = 0) → y = 0) :
    (∑ x, sg (q x)) ^ 2 = Fintype.card H := by
  classical
  have t2 : ∀ t : ZMod 2, t + t = 0 := by decide
  have B0 : ∀ y, B 0 y = 0 := fun y => by
    have := hB 0 0 y
    rw [add_zero] at this
    simpa using this
  have B0' : ∀ x, B x 0 = 0 := fun x => by
    have h1 := hq x 0
    have h2 := hq 0 0
    rw [add_zero] at h1
    rw [add_zero, B0, t2, add_zero] at h2
    rw [h2] at h1
    simpa using h1
  have q0 : q 0 = 0 := by have := hq 0 0; rw [add_zero, B0, t2, add_zero] at this; exact this
  have key : ∀ u, ∑ x, sg (B x u) = if u = 0 then (Fintype.card H : ℤ) else 0 := by
    intro u
    split_ifs with hu
    · subst hu; simp [B0', sg]
    · obtain ⟨x₀, hx⟩ : ∃ x, B x u ≠ 0 := by
        by_contra h; push Not at h; exact hu (hn u h)
      have h1 : ∑ x, sg (B x u) = ∑ x, sg (B (x + x₀) u) :=
        (Equiv.sum_comp (Equiv.addRight x₀) (fun x => sg (B x u))).symm
      have h2 : sg (B x₀ u) = -1 := by unfold sg; rw [if_neg hx]
      simp only [hB, sg_add, h2, mul_neg, mul_one, sum_neg_distrib] at h1
      linarith
  rw [_root_.sq, sum_mul_sum]
  have e1 : ∀ x, ∑ y, sg (q x) * sg (q y) = ∑ u, sg (q u) * sg (B x u) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [← sg_add, ← sg_add, hq]
    congr 1
    linear_combination t2 (q x)
  simp only [e1]
  rw [sum_comm]
  simp only [← mul_sum, key]
  simp [q0, sg]

/-- A nondegenerate quadratic form on a space with `2 ^ n` elements: `n = 2 g`, and the value 1 is
taken `2^(g-1) (2^g - 1)` or `2^(g-1) (2^g + 1)` times. -/
theorem arf_count (hq : ∀ x y, q (x + y) = q x + q y + B x y)
    (hB : ∀ x x' y, B (x + x') y = B x y + B x' y) (hn : ∀ y, (∀ x, B x y = 0) → y = 0)
    {n : ℕ} (hc : Fintype.card H = 2 ^ n) :
    ∃ g, n = 2 * g ∧ (2 * (univ.filter fun x => q x = 1).card = 2 ^ g * (2 ^ g - 1) ∨
      2 * (univ.filter fun x => q x = 1).card = 2 ^ g * (2 ^ g + 1)) := by
  classical
  have h1 := sum_sg_sq hq hB hn
  set S := ∑ x, sg (q x) with hS
  have h2 : S = 2 ^ n - 2 * ((univ.filter fun x => q x = 1).card : ℤ) := by
    have : ∀ x, sg (q x) = 1 - 2 * (if q x = 1 then 1 else 0) := fun x => by
      generalize q x = t; revert t; decide
    rw [hS, sum_congr rfl fun x _ => this x, sum_sub_distrib, ← mul_sum]
    simp [hc]
  rw [hc] at h1
  have h3 : S.natAbs ^ 2 = 2 ^ n := by
    zify; rw [sq_abs, h1]; push_cast; rfl
  obtain ⟨g, -, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (h3 ▸ dvd_pow_self S.natAbs two_ne_zero)
  have h4 : n = 2 * g := by
    rw [hg, ← pow_mul] at h3
    have := Nat.pow_right_injective le_rfl h3
    omega
  refine ⟨g, h4, ?_⟩
  have h5 : (2 : ℤ) ^ n = 2 ^ g * 2 ^ g := by rw [h4, two_mul, pow_add]
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rcases Int.natAbs_eq S with h | h <;> rw [hg] at h <;> push_cast at h
  · left; zify [hp]; linarith
  · right; zify; linarith

end ShortestLoop
