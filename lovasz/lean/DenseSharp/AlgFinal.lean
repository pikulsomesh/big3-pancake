import DenseSharp.AlgBound

/-! Few mixed values and a small even pure value, for `|bc| ≥ 10^42` and
`λ > |bc|/(2.8·10^6)`; also with general `ε` and `K`. -/

namespace DenseSharp

open Finset Dense
open scoped Classical

variable {G : Type*} [Group G]

section final
variable {a b c : G} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1) (h3 : (a * b) ^ 3 = 1)
  (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)

include a2 b2 c2 h3 hF

/-- `P + 3M ≥ ε|bc|` with `|bc|` odd and large: `M < 0.31 ε |bc|`, and a small even pure value. -/
theorem few_mixed_and_even_pure (hodd : Odd (orderOf (c * b))) {ε : ℝ} (ε0 : 0 < ε) {K : ℕ}
    (hM : (1040 * 10 ^ 12 : ℝ) ^ 5 <
      ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (31 / 100 * ε) ^ 17) ^ 5 * (orderOf (c * b) : ℝ) ^ 17)
    (hP : (1538 * 10 ^ 3 * (2 * K : ℝ) ^ 8) ^ 5 <
      ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (7 / 100 * ε) ^ 13) ^ 5 * (orderOf (c * b) : ℝ) ^ 18)
    (h : ε * orderOf (c * b) ≤ pureCount a b c + 3 * mixedCount a b c) :
    (mixedCount a b c : ℝ) < 31 / 100 * ε * orderOf (c * b) ∧
      ∃ y : ℕ, Even y ∧ 0 < y ∧ K * y ≤ orderOf (c * b) ∧ Dense.Pure a b c y := by
  have H := sys_of a2 b2 c2 h3 hF
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  rw [em] at hodd hM hP h ⊢
  have m0 : 0 < m := hodd.pos
  have : NeZero m := ⟨m0.ne'⟩
  have eP : pureCount a b c = (Sys.pset (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
      ((b * a) * (c * b) * (b * a)⁻¹) m).card := by
    rw [pureCount, em, card_range_zmod fun x : ℕ => Dense.Pure a b c x]
    simp only [Dense.Pure, H.pure_iff, Sys.pset]
  have eM : mixedCount a b c = (Sys.mset (c * b) ((b * a)⁻¹ * (c * b) * (b * a)) (b * a) m).card := by
    rw [mixedCount, em, card_range_zmod fun x : ℕ => Mixed a b c x]
    simp only [Mixed, MixedWith, H.mixed_iff, Sys.mset]
  have hMix : (mixedCount a b c : ℝ) < 31 / 100 * ε * m := by
    by_contra hc
    push Not at hc
    have := mixed_bound H em hodd (μ := 31 / 100 * ε) (by positivity)
      (by rw [← eM]; linarith)
    linarith
  refine ⟨hMix, ?_⟩
  have hπ : 7 / 100 * ε * m ≤ (Sys.pset (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
      ((b * a) * (c * b) * (b * a)⁻¹) m).card := by
    rw [← eP]; linarith
  rcases pure_bound H em hodd (2 * K) (π := 7 / 100 * ε) (by positivity) hπ with
    ⟨g, gm, gW, x, hx⟩ | h1
  · have go : Odd g := Odd.of_dvd_nat hodd gm
    have g0 : 0 < g := go.pos
    have r0 := Int.emod_nonneg x (by exact_mod_cast g0.ne' : (g : ℤ) ≠ 0)
    have r1 := Int.emod_lt_of_pos x (by exact_mod_cast g0 : (0 : ℤ) < g)
    have dv := Int.emod_add_mul_ediv x g
    have val : ∀ j : ℤ, ∀ y : ℕ, (y : ℤ) = x % g + g * j → Dense.Pure a b c y := by
      intro j y hy
      refine (H.pure_iff _).2 ?_
      have := hx (j - x / g)
      rwa [show x + g * (j - x / g) = (y : ℤ) by rw [hy]; linarith [mul_sub (g : ℤ) j (x / g)]]
        at this
    have fin : ∀ y : ℕ, y ≤ 2 * g → K * y ≤ m := fun y hy => by
      calc K * y ≤ K * (2 * g) := by gcongr
        _ = g * (2 * K) := by ring
        _ ≤ m := gW.le
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = x % g := ⟨_, Int.toNat_of_nonneg r0⟩
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · exact ⟨2 * g, even_two_mul g, by omega, fin _ le_rfl,
        val 2 _ (by rw [← hz, h0]; push_cast; ring)⟩
    · rcases Nat.even_or_odd z with h2 | h2
      · exact ⟨z, h2, h0, fin _ (by omega), val 0 _ (by rw [hz]; ring)⟩
      · exact ⟨z + g, h2.add_odd go, by omega, fin _ (by omega),
          val 1 _ (by rw [← hz]; push_cast; ring)⟩
  · exfalso
    push_cast at h1
    linarith

/-- The same from the failure of `ColCommon`, for `ε|bc| ≤ L + 1`, `ε ≤ 1/8`, and `|bc|` with
`(1.04·10^15)⁵ < ((8/13)⁸ (5/13)⁵ (0.31 ε)¹⁷)⁵ |bc|¹⁷` and
`(1.538·10^6 (2K)⁸)⁵ < ((8/13)⁸ (5/13)⁵ (0.07 ε)¹³)⁵ |bc|¹⁸`. -/
theorem even_pure_of_not_colCommon_param (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hodd : Odd (orderOf (c * b))) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 8) {K : ℕ}
    (hM : (1040 * 10 ^ 12 : ℝ) ^ 5 <
      ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (31 / 100 * ε) ^ 17) ^ 5 * (orderOf (c * b) : ℝ) ^ 17)
    (hP : (1538 * 10 ^ 3 * (2 * K : ℝ) ^ 8) ^ 5 <
      ((8 / 13) ^ 8 * (5 / 13) ^ 5 * (7 / 100 * ε) ^ 13) ^ 5 * (orderOf (c * b) : ℝ) ^ 18)
    {L : ℕ} (hL : ε * orderOf (c * b) ≤ L + 1) (h : ¬ ColCommon a (Subgroup.closure {b, c}) L) :
    20 * mixedCount a b c ≤ orderOf (c * b) ∧
      L < pureCount a b c + 3 * mixedCount a b c ∧
      ∃ y : ℕ, Even y ∧ 0 < y ∧ K * y ≤ orderOf (c * b) ∧ Dense.Pure a b c y := by
  have h1 := lt_of_not_colCommon a2 b2 c2 h3 rfl hF χ xa xb xc hodd.pos h
  have h2 : (L : ℝ) + 1 ≤ pureCount a b c + 3 * mixedCount a b c := by exact_mod_cast h1
  obtain ⟨h4, h5⟩ := few_mixed_and_even_pure a2 b2 c2 h3 hF hodd ε0 hM hP (hL.trans h2)
  refine ⟨?_, h1, h5⟩
  have h6 : 31 / 100 * ε * orderOf (c * b) ≤ 31 / 100 * (1 / 8) * orderOf (c * b) := by gcongr
  have h7 : 20 * (mixedCount a b c : ℝ) ≤ orderOf (c * b) := by linarith
  exact_mod_cast h7

/-- `|bc| ≥ 10^42` and `L + 1 ≥ |bc|/(2.8·10^6)`: few mixed values, and an even pure value
`y > 0` with `100000 y ≤ |bc|`. -/
theorem even_pure_of_not_colCommon (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hodd : Odd (orderOf (c * b))) (hm : 10 ^ 42 ≤ orderOf (c * b)) {L : ℕ}
    (hL : orderOf (c * b) ≤ 28 * 10 ^ 5 * (L + 1)) (h : ¬ ColCommon a (Subgroup.closure {b, c}) L) :
    20 * mixedCount a b c ≤ orderOf (c * b) ∧
      L < pureCount a b c + 3 * mixedCount a b c ∧
      ∃ y : ℕ, Even y ∧ 0 < y ∧ 100000 * y ≤ orderOf (c * b) ∧ Dense.Pure a b c y := by
  have hmR : (10 : ℝ) ^ 42 ≤ orderOf (c * b) := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ (10 : ℝ) ^ 42 := by positivity
  refine even_pure_of_not_colCommon_param a2 b2 c2 h3 hF χ xa xb xc hodd
    (ε := 1 / (28 * 10 ^ 5)) (by norm_num) (by norm_num) ?_ ?_ ?_ h
  · have h17 : ((10 : ℝ) ^ 42) ^ 17 ≤ (orderOf (c * b) : ℝ) ^ 17 := pow_le_pow_left₀ m0 hmR 17
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h17 (by positivity))
    norm_num
  · have h18 : ((10 : ℝ) ^ 42) ^ 18 ≤ (orderOf (c * b) : ℝ) ^ 18 := pow_le_pow_left₀ m0 hmR 18
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h18 (by positivity))
    norm_num
  · have : (orderOf (c * b) : ℝ) ≤ 28 * 10 ^ 5 * ((L : ℝ) + 1) := by exact_mod_cast hL
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num)]
    linarith

end final
end DenseSharp
