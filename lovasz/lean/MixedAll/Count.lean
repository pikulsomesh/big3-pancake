import DenseSharp.AlgFinal

/-! Many pure and mixed values give a pure value `-p` with a small `p > 0`, for `|bc|` odd. -/

namespace MixedAll

open Finset Dense DenseSharp
open scoped Classical

variable {G : Type*} [Group G]

section
variable {a b c : G} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1) (h3 : (a * b) ^ 3 = 1)
  (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)

include a2 b2 c2 h3 hF

/-- `|bc|` odd, at least `3 · 10³⁰`, and `P + 3M ≥ |bc| / 22700` for the numbers `P` of pure and `M`
of mixed values: there is a pure value `-p` with `0 < p` and `21000 p < |bc|`. -/
theorem neg_pure_of_many (hodd : Odd (orderOf (c * b))) (hm : 3 * 10 ^ 30 ≤ orderOf (c * b))
    (h : orderOf (c * b) ≤ 22700 * (pureCount a b c + 3 * mixedCount a b c)) :
    ∃ p : ℕ, 0 < p ∧ 21000 * p < orderOf (c * b) ∧ Dense.Pure a b c (-p) := by
  have H := sys_of a2 b2 c2 h3 hF
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  rw [em] at hodd hm h ⊢
  have m0 : 0 < m := hodd.pos
  have : NeZero m := ⟨m0.ne'⟩
  have eP : pureCount a b c = (Sys.pset (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
      ((b * a) * (c * b) * (b * a)⁻¹) m).card := by
    rw [pureCount, em, card_range_zmod fun x : ℕ => Dense.Pure a b c x]
    simp only [Dense.Pure, H.pure_iff, Sys.pset]
  have eM : mixedCount a b c = (Sys.mset (c * b) ((b * a)⁻¹ * (c * b) * (b * a)) (b * a) m).card := by
    rw [mixedCount, em, card_range_zmod fun x : ℕ => Mixed a b c x]
    simp only [Mixed, MixedWith, H.mixed_iff, Sys.mset]
  have hmR : (3 * 10 ^ 30 : ℝ) ≤ m := by exact_mod_cast hm
  have m30 : (0 : ℝ) ≤ 3 * 10 ^ 30 := by positivity
  have hR : (m : ℝ) ≤ 22700 * (pureCount a b c + 3 * mixedCount a b c) := by exact_mod_cast h
  -- few mixed values
  have hMix : (mixedCount a b c : ℝ) < 47 / 200 * (1 / 22700) * m := by
    by_contra hc
    push Not at hc
    have h1 := mixed_bound H em hodd (μ := 47 / 200 * (1 / 22700)) (by norm_num)
      (by rw [← eM]; linarith)
    have h17 : ((3 * 10 ^ 30 : ℝ)) ^ 17 ≤ (m : ℝ) ^ 17 := pow_le_pow_left₀ m30 hmR 17
    have h2 : (1040 * 10 ^ 12 : ℝ) ^ 5 < ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (47 / 200 * (1 / 22700)) ^ 17) ^ 5 *
        (3 * 10 ^ 30) ^ 17 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h17 (by positivity :
      (0 : ℝ) ≤ ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (47 / 200 * (1 / 22700)) ^ 17) ^ 5)
    linarith
  have hπ : (59 / 200 * (1 / 22700) * m : ℝ) ≤ ((Sys.pset (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
      ((b * a) * (c * b) * (b * a)⁻¹) m).card : ℝ) := by
    rw [← eP]; linarith
  rcases pure_bound H em hodd 21000 (π := 59 / 200 * (1 / 22700)) (by norm_num) hπ with
    ⟨g, gm, gW, x, hx⟩ | h1
  · have g0 : 0 < g := Nat.pos_of_dvd_of_pos gm m0
    have gz : (0 : ℤ) < g := by exact_mod_cast g0
    have r0 := Int.emod_nonneg (-x) gz.ne'
    have r1 := Int.emod_lt_of_pos (-x) gz
    have dv := Int.emod_add_mul_ediv (-x) g
    have val : ∀ (k : ℤ) (p : ℕ), x + g * k = -(p : ℤ) → Dense.Pure a b c (-(p : ℤ)) := by
      intro k p hk
      refine (H.pure_iff _).2 ?_
      have := hx k
      rwa [hk] at this
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = (-x) % g := ⟨_, Int.toNat_of_nonneg r0⟩
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · refine ⟨g, g0, by omega, val ((-x) / g - 1) g ?_⟩
      rw [h0] at hz
      push_cast at hz
      rw [mul_sub, mul_one]
      linarith
    · have hzg : (z : ℤ) < g := by rw [hz]; exact r1
      refine ⟨z, h0, by omega, val ((-x) / g) z ?_⟩
      linarith
  · exfalso
    have h18 : ((3 * 10 ^ 30 : ℝ)) ^ 18 ≤ (m : ℝ) ^ 18 := pow_le_pow_left₀ m30 hmR 18
    have h2 : (1538 * 10 ^ 3 * (21000 : ℝ) ^ 8) ^ 5 <
        ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (59 / 200 * (1 / 22700)) ^ 13) ^ 5 * (3 * 10 ^ 30) ^ 18 := by
      norm_num
    have h3 := mul_le_mul_of_nonneg_left h18 (by positivity :
      (0 : ℝ) ≤ ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (59 / 200 * (1 / 22700)) ^ 13) ^ 5)
    push_cast at h1
    linarith

end

end MixedAll
