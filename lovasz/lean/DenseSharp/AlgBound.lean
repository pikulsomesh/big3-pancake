import DenseSharp.AlgIneq
import DenseSharp.AlgTable

/-! Explicit bounds: if `M ≥ μ m` then `((8/13)⁸ (5/13)⁵ μ¹⁷)⁵ m¹⁷ ≤ (1.04·10^15)⁵`; if
`P ≥ π m` and no coset of a subgroup of order `> W` is pure, then
`((8/13)⁸ (5/13)⁵ π¹³)⁵ m¹⁸ ≤ (1.538·10^6 W⁸)⁵`. Here `α = 5/13` and the exponent `4/5`. -/

namespace DenseSharp

open Finset Dense
open scoped Classical

lemma nu_pos {m : ℕ} (hm : m ≠ 0) : 0 < nu m := by
  unfold nu divSum
  have hmem : m ∈ m.divisors := Nat.mem_divisors_self m hm
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun d _ => ?_) hmem)
  · unfold nuF zp
    rw [Nat.div_self (Nat.pos_of_ne_zero hm)]
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    positivity
  · unfold nuF; exact mul_nonneg (by positivity) (zp_nonneg d)

/-- From `(A (A - N))² ≤ m Q R`, `N ≤ α A` and `Q^(4/5) = X/(αA)`. -/
lemma core_pow {A N X Q R α m : ℝ} (A0 : 0 < A) (α0 : 0 < α) (α1 : α < 1) (X0 : 0 < X)
    (hQ : Q = (X / (α * A)) ^ ((5 : ℝ) / 4)) (hN : N ≤ α * A)
    (h : (A * (A - N)) ^ 2 ≤ m * Q * R) :
    (1 - α) ^ 8 * α ^ 5 * A ^ 21 ≤ (m * R) ^ 4 * X ^ 5 := by
  have y0 : 0 < X / (α * A) := by positivity
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Q4 : Q ^ 4 = (X / (α * A)) ^ 5 := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul y0.le, ← Real.rpow_natCast]
    norm_num
  have h1 : ((1 - α) * A ^ 2) ^ 2 ≤ m * Q * R := by
    refine le_trans ?_ h
    have : (1 - α) * A ^ 2 ≤ A * (A - N) := by nlinarith
    exact pow_le_pow_left₀ (by nlinarith) this 2
  have h2 : (((1 - α) * A ^ 2) ^ 2) ^ 4 ≤ (m * Q * R) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have e : (m * Q * R) ^ 4 = (m * R) ^ 4 * (X / (α * A)) ^ 5 := by rw [← Q4]; ring
  rw [e, div_pow] at h2
  rw [← mul_div_assoc] at h2
  have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < (α * A) ^ 5)).1 h2
  calc (1 - α) ^ 8 * α ^ 5 * A ^ 21 = (((1 - α) * A ^ 2) ^ 2) ^ 4 * (α * A) ^ 5 := by ring
    _ ≤ _ := h3

/-- `w = m^(1/5)`. -/
lemma fifth_root (m : ℕ) (hm : m ≠ 0) :
    ∃ w : ℝ, 0 < w ∧ w ^ 5 = m ∧ (m : ℝ) ^ (-(3 / 5 : ℝ)) * w ^ 3 = 1 ∧
      (m : ℝ) ^ (-(2 / 5 : ℝ)) * w ^ 2 = 1 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  refine ⟨(m : ℝ) ^ (1 / 5 : ℝ), by positivity, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul m0.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul m0.le, ← Real.rpow_add m0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul m0.le, ← Real.rpow_add m0]; norm_num

variable {G : Type*} [Group G] {a b r s u w : G} {m : ℕ} [NeZero m]

/-- The number of mixed values is small. -/
theorem mixed_bound (H : Sys a b r s u w) (hm : orderOf r = m) (hodd : Odd m) {μ : ℝ} (μ0 : 0 < μ)
    (hμ : μ * m ≤ (Sys.mset r s w m).card) :
    ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17) ^ 5 * (m : ℝ) ^ 17 ≤ (1040 * 10 ^ 12) ^ 5 := by
  set M : ℝ := ((Sys.mset r s w m).card : ℝ)
  have mpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hμ
  have X0 : 0 < (m : ℝ) * nu m := mul_pos mpos (nu_pos (NeZero.ne m))
  set Q := ((m : ℝ) * nu m / (5 / 13 * M)) ^ ((5 : ℝ) / 4) with hQ
  have y0 : 0 < (m : ℝ) * nu m / (5 / 13 * M) := by positivity
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have hN : (bigCount m Q : ℝ) ≤ 5 / 13 * M := by
    have h1 := rankin (m := m) Q0
    have h2 : Q ^ (4 / 5 : ℝ) = (m : ℝ) * nu m / (5 / 13 * M) := by
      rw [hQ, ← Real.rpow_mul y0.le]; norm_num
    rw [h2, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 5 / 13 * M)] at h1
    have : (bigCount m Q : ℝ) * (m * nu m) ≤ (5 / 13 * M) * (m * nu m) := by linarith
    exact le_of_mul_le_mul_right this X0
  have hN' : bigCount m Q ≤ (Sys.mset r s w m).card := by
    have : (bigCount m Q : ℝ) ≤ M := by linarith
    exact Nat.cast_le.1 this
  have h := mixed_ineq H hm hodd Q0.le hN'
  have hc := core_pow M0 (by norm_num : (0 : ℝ) < 5 / 13) (by norm_num) X0 hQ hN h
  obtain ⟨v, v0, v5, v3, -⟩ := fifth_root m (NeZero.ne m)
  have hHM := HM_le hodd
  unfold HM at hHM
  have hT : tau2 m ^ 4 * nu m ^ 5 ≤ 1040 * 10 ^ 12 * v ^ 3 := by
    have := mul_le_mul_of_nonneg_right hHM (by positivity : (0 : ℝ) ≤ v ^ 3)
    rw [mul_assoc (tau2 m ^ 4 * nu m ^ 5), v3, mul_one] at this
    exact this
  -- `(3/13)⁸... M¹⁷ ≤ m¹³ τ₂⁴ ν⁵`
  have h2 : (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * M ^ 17 * M ^ 4 ≤
      (m : ℝ) ^ 13 * (tau2 m ^ 4 * nu m ^ 5) * M ^ 4 := by
    calc (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * M ^ 17 * M ^ 4 = (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * M ^ 21 := by ring
      _ ≤ _ := hc
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17 * v ^ 85 ≤ 1040 * 10 ^ 12 * v ^ 68 := by
    have e1 : (m : ℝ) = v ^ 5 := v5.symm
    have h5 : (μ * m) ^ 17 ≤ M ^ 17 := pow_le_pow_left₀ (by positivity) hμ 17
    calc (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17 * v ^ 85
        = (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * (μ * m) ^ 17 := by rw [e1]; ring
      _ ≤ (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * M ^ 17 := by gcongr
      _ ≤ (m : ℝ) ^ 13 * (tau2 m ^ 4 * nu m ^ 5) := h3
      _ ≤ (m : ℝ) ^ 13 * (1040 * 10 ^ 12 * v ^ 3) := by gcongr
      _ = _ := by rw [e1]; ring
  have h6 : (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17 * v ^ 17 ≤ 1040 * 10 ^ 12 := by
    have : ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17 * v ^ 17) * v ^ 68 ≤
        1040 * 10 ^ 12 * v ^ 68 := by
      calc _ = (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17 * v ^ 85 := by ring
        _ ≤ _ := h4
    exact le_of_mul_le_mul_right this (by positivity)
  have h7 := pow_le_pow_left₀ (by positivity) h6 5
  calc ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17) ^ 5 * (m : ℝ) ^ 17
      = ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * μ ^ 17 * v ^ 17) ^ 5 := by rw [← v5]; ring
    _ ≤ _ := h7

/-- Many pure values: a large pure coset, or a bound for `m`. -/
theorem pure_bound (H : Sys a b r s u w) (hm : orderOf r = m) (hodd : Odd m) (W : ℕ) {π : ℝ}
    (π0 : 0 < π) (hπ : π * m ≤ (Sys.pset r s u m).card) :
    (∃ g : ℕ, g ∣ m ∧ g * W < m ∧ ∃ x : ℤ, ∀ k : ℤ,
      r ^ (x + g * k) * u ^ (x + g * k) * s ^ (x + g * k) = 1) ∨
    ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13) ^ 5 * (m : ℝ) ^ 18 ≤
      (1538 * 10 ^ 3 * (W : ℝ) ^ 8) ^ 5 := by
  set P : ℝ := ((Sys.pset r s u m).card : ℝ)
  have mpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hπ
  have X0 : 0 < (m : ℝ) * nu m := mul_pos mpos (nu_pos (NeZero.ne m))
  set Q := ((m : ℝ) * nu m / (5 / 13 * P)) ^ ((5 : ℝ) / 4) with hQ
  have y0 : 0 < (m : ℝ) * nu m / (5 / 13 * P) := by positivity
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have hN : (bigCount m Q : ℝ) ≤ 5 / 13 * P := by
    have h1 := rankin (m := m) Q0
    have h2 : Q ^ (4 / 5 : ℝ) = (m : ℝ) * nu m / (5 / 13 * P) := by
      rw [hQ, ← Real.rpow_mul y0.le]; norm_num
    rw [h2, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 5 / 13 * P)] at h1
    have : (bigCount m Q : ℝ) * (m * nu m) ≤ (5 / 13 * P) * (m * nu m) := by linarith
    exact le_of_mul_le_mul_right this X0
  have hN' : bigCount m Q ≤ (Sys.pset r s u m).card := by
    have : (bigCount m Q : ℝ) ≤ P := by linarith
    exact Nat.cast_le.1 this
  rcases pure_ineq H hm W Q0.le hN' with hc | h
  · exact Or.inl hc
  right
  have hc := core_pow P0 (by norm_num : (0 : ℝ) < 5 / 13) (by norm_num) X0 hQ hN h
  obtain ⟨v, v0, v5, -, v2⟩ := fifth_root m (NeZero.ne m)
  have hHP := HP_le hodd
  unfold HP at hHP
  have hT : nu m ^ 5 ≤ 1538 * 10 ^ 3 * v ^ 2 := by
    have := mul_le_mul_of_nonneg_right hHP (by positivity : (0 : ℝ) ≤ v ^ 2)
    rw [mul_assoc (nu m ^ 5), v2, mul_one] at this
    exact this
  have h2 : (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * P ^ 13 * P ^ 8 ≤
      (m : ℝ) ^ 9 * (W : ℝ) ^ 8 * nu m ^ 5 * P ^ 8 := by
    calc (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * P ^ 13 * P ^ 8 =
          (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * P ^ 21 := by ring
      _ ≤ _ := hc
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13 * v ^ 65 ≤
      1538 * 10 ^ 3 * (W : ℝ) ^ 8 * v ^ 47 := by
    have e1 : (m : ℝ) = v ^ 5 := v5.symm
    have h5 : (π * m) ^ 13 ≤ P ^ 13 := pow_le_pow_left₀ (by positivity) hπ 13
    calc (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13 * v ^ 65
        = (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * (π * m) ^ 13 := by rw [e1]; ring
      _ ≤ (1 - 5 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * P ^ 13 := by gcongr
      _ ≤ (m : ℝ) ^ 9 * (W : ℝ) ^ 8 * nu m ^ 5 := h3
      _ ≤ (m : ℝ) ^ 9 * (W : ℝ) ^ 8 * (1538 * 10 ^ 3 * v ^ 2) := by gcongr
      _ = _ := by rw [e1]; ring
  have h6 : (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13 * v ^ 18 ≤ 1538 * 10 ^ 3 * (W : ℝ) ^ 8 := by
    have : ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13 * v ^ 18) * v ^ 47 ≤
        1538 * 10 ^ 3 * (W : ℝ) ^ 8 * v ^ 47 := by
      calc _ = (8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13 * v ^ 65 := by ring
        _ ≤ _ := h4
    exact le_of_mul_le_mul_right this (by positivity)
  have h7 := pow_le_pow_left₀ (by positivity) h6 5
  calc ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13) ^ 5 * (m : ℝ) ^ 18
      = ((8 / 13 : ℝ) ^ 8 * (5 / 13) ^ 5 * π ^ 13 * v ^ 18) ^ 5 := by rw [← v5]; ring
    _ ≤ _ := h7

end DenseSharp
