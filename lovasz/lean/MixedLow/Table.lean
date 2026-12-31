import MixedLow.MixCount
import DenseSharp.AlgMult

/-! Two divisor sums of an odd number `m`: `f(m) = Σ_{e ∣ m} φ(e)/e` has `f(m)⁵ ≤ 1902 m`, and
`h(m) = Σ_{d ∣ m} d^(-1/2)` has `h(m)¹⁶ ≤ 1015000000 m`. -/

namespace MixedLow

open Finset DenseSharp

/-- `Σ_{d ∣ N} φ(N/d)/(N/d)`. -/
noncomputable def fF (N d : ℕ) : ℝ := (Nat.totient (N / d) : ℝ) / ((N / d : ℕ) : ℝ)
noncomputable def fs (N : ℕ) : ℝ := divSum fF N

/-- `Σ_{d ∣ N} 1/√d`. -/
noncomputable def hF' (_ d : ℕ) : ℝ := (√(d : ℝ))⁻¹
noncomputable def hs (N : ℕ) : ℝ := divSum hF' N

lemma fs_mul {m n : ℕ} (h : m.Coprime n) : fs (m * n) = fs m * fs n := by
  refine divSum_mul _ h fun d₁ hd₁ d₂ hd₂ => ?_
  have e1 := Nat.dvd_of_mem_divisors hd₁
  have e2 := Nat.dvd_of_mem_divisors hd₂
  have c : (m / d₁).Coprime (n / d₂) :=
    (h.coprime_dvd_left (Nat.div_dvd_of_dvd e1)).coprime_dvd_right (Nat.div_dvd_of_dvd e2)
  unfold fF
  rw [div_mul_div e1 e2, Nat.totient_mul c]
  push_cast
  ring

lemma hs_mul {m n : ℕ} (h : m.Coprime n) : hs (m * n) = hs m * hs n := by
  refine divSum_mul _ h fun d₁ _ d₂ _ => ?_
  unfold hF'
  push_cast
  rw [Real.sqrt_mul (by positivity), mul_inv]

lemma fs_one : fs 1 = 1 := by simp [fs, divSum, fF]
lemma hs_one : hs 1 = 1 := by simp [hs, divSum, hF']

lemma fs_nonneg (N : ℕ) : 0 ≤ fs N := by
  unfold fs divSum fF; exact Finset.sum_nonneg fun d _ => by positivity

lemma hs_nonneg (N : ℕ) : 0 ≤ hs N := by
  unfold hs divSum hF'; exact Finset.sum_nonneg fun d _ => by positivity

lemma fs_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fs (p ^ k) = 1 + k * (1 - 1 / (p : ℝ)) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold fs divSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ]
  simp only [Function.Embedding.coeFn_mk, fF]
  rw [Nat.pow_div le_rfl hp.pos, Nat.sub_self, pow_zero, Nat.totient_one]
  rw [Finset.sum_congr rfl (g := fun _ => (1 - 1 / (p : ℝ))) fun i hi => ?_]
  · rw [sum_const, card_range, nsmul_eq_mul]; simp [add_comm]
  · have hi := Finset.mem_range.1 hi
    rw [Nat.pow_div hi.le hp.pos, Nat.totient_prime_pow hp (by omega), Nat.cast_mul,
      Nat.cast_sub hp.one_le]
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    rw [hj]
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp

lemma hs_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    hs (p ^ k) = ∑ i ∈ range (k + 1), (√(p : ℝ))⁻¹ ^ i := by
  unfold hs divSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, hF']
  push_cast
  rw [inv_pow]
  congr 1
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih (by simp at *; omega), pow_succ]

/-- The linear tail: from `k₀` on, the bound at `k` gives the bound at `k + 1`. -/
lemma lin_tail {q c p : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (p0 : 0 < p) {k₀ : ℕ}
    (hr : ((k₀ + 2 : ℝ) / (k₀ + 1)) ^ 5 ≤ p) (h0 : (1 + k₀ * q) ^ 5 ≤ c * p ^ k₀) {k : ℕ}
    (hk : k₀ ≤ k) : (1 + k * q) ^ 5 ≤ c * p ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    have a0 : (0 : ℝ) ≤ k₀ := by positivity
    have h1 : 1 + ((k + 1 : ℕ) : ℝ) * q ≤ (k₀ + 2 : ℝ) / (k₀ + 1) * (1 + k * q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hk') q0]
    calc (1 + ((k + 1 : ℕ) : ℝ) * q) ^ 5 ≤ ((k₀ + 2 : ℝ) / (k₀ + 1) * (1 + k * q)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) h1 5
      _ = ((k₀ + 2 : ℝ) / (k₀ + 1)) ^ 5 * (1 + k * q) ^ 5 := by ring
      _ ≤ p * (c * p ^ k) := mul_le_mul hr ih (by positivity) p0.le
      _ = _ := by ring

/-- The constants for `f⁵`. -/
noncomputable def c5 (p : ℕ) : ℝ :=
  if p = 3 then 9 else if p = 5 then 4753 / 1000 else if p = 7 then 3156 / 1000 else
  if p = 11 then 2306 / 1000 else if p = 13 then 2024 / 1000 else if p = 17 then 1622 / 1000 else
  if p = 19 then 1474 / 1000 else if p = 23 then 1247 / 1000 else if p = 29 then 1012 / 1000 else 1

/-- The constants for `h¹⁶`. -/
noncomputable def c16 (p : ℕ) : ℝ :=
  if p = 3 then 5433 else if p = 5 then 11770 / 100 else if p = 7 then 2415 / 100 else
  if p = 11 then 617 / 100 else if p = 13 then 387 / 100 else if p = 17 then 191 / 100 else
  if p = 19 then 144 / 100 else 1

lemma one_le_c5 (p : ℕ) : 1 ≤ c5 p := by unfold c5; split_ifs <;> norm_num
lemma one_le_c16 (p : ℕ) : 1 ≤ c16 p := by unfold c16; split_ifs <;> norm_num

lemma loc5 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    (1 + k * (1 - 1 / (p : ℝ))) ^ 5 ≤ c5 p * p ^ k := by
  by_cases h31 : p < 31
  · have hsmall : ∀ q c : ℝ, 0 ≤ q → q ≤ 1 → 3 ≤ (p : ℝ) → 0 ≤ c →
        (1 + ((0 : ℕ) : ℝ) * q) ^ 5 ≤ c * p ^ 0 → (1 + ((1 : ℕ) : ℝ) * q) ^ 5 ≤ c * p ^ 1 →
        (1 + ((2 : ℕ) : ℝ) * q) ^ 5 ≤ c * p ^ 2 → (1 + ((3 : ℕ) : ℝ) * q) ^ 5 ≤ c * p ^ 3 →
        (1 + ((4 : ℕ) : ℝ) * q) ^ 5 ≤ c * p ^ 4 → (1 + k * q) ^ 5 ≤ c * p ^ k := by
      intro q c q0 q1 p3 c0 a0 a1 a2 a3 a4
      by_cases hk : 4 ≤ k
      · exact lin_tail q0 q1 (by linarith) (k₀ := 4) (by norm_num; linarith) a4 hk
      · interval_cases k <;> assumption
    interval_cases p <;> first
      | exact absurd rfl h2
      | (exfalso; revert hp; norm_num; done)
      | (apply hsmall <;> norm_num [c5])
  · push Not at h31
    have p31 : (31 : ℝ) ≤ p := by exact_mod_cast h31
    have hc : c5 p = 1 := by
      unfold c5
      repeat rw [ite_eq_right (by omega)]
    rw [hc]
    have q0 : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have q1 : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    refine lin_tail q0 q1 (by linarith) (k₀ := 1) (by norm_num; linarith) ?_ hk
    by_cases h32 : p = 31
    · subst h32; norm_num
    · have p32 : (32 : ℝ) ≤ p := by exact_mod_cast (show 32 ≤ p by omega)
      calc (1 + ((1 : ℕ) : ℝ) * (1 - 1 / (p : ℝ))) ^ 5 ≤ 2 ^ 5 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 5
            push_cast; linarith
        _ ≤ 1 * (p : ℝ) ^ 1 := by
            rw [one_mul, pow_one]; exact le_trans (by norm_num) p32

/-- A geometric sum with `z ≤ b`: checks below `e`, and the full series at `e`. -/
lemma geo_loc {z b c p : ℝ} (z0 : 0 ≤ z) (zb : z ≤ b) (b1 : b < 1) (p1 : 1 ≤ p) (c0 : 0 ≤ c) (e : ℕ)
    (hsm : ∀ k < e, (∑ i ∈ range (k + 1), b ^ i) ^ 16 ≤ c * p ^ k)
    (he : (1 / (1 - b)) ^ 16 ≤ c * p ^ e) (k : ℕ) :
    (∑ i ∈ range (k + 1), z ^ i) ^ 16 ≤ c * p ^ k := by
  have b0 := z0.trans zb
  have h1 : ∑ i ∈ range (k + 1), z ^ i ≤ ∑ i ∈ range (k + 1), b ^ i :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ z0 zb i
  have h2 : (∑ i ∈ range (k + 1), z ^ i) ^ 16 ≤ (∑ i ∈ range (k + 1), b ^ i) ^ 16 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg z0 i) h1 16
  by_cases hk : k < e
  · exact h2.trans (hsm k hk)
  push Not at hk
  have h3 : ∑ i ∈ range (k + 1), b ^ i ≤ 1 / (1 - b) := by
    rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
    have := pow_nonneg b0 (k + 1)
    linarith
  refine h2.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg b0 i) h3 16).trans
    (he.trans ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 hk) c0

lemma inv_sqrt_le {p b : ℝ} (p0 : 0 < p) (b0 : 0 < b) (h : 1 ≤ p * b ^ 2) : (√p)⁻¹ ≤ b := by
  rw [inv_le_comm₀ (Real.sqrt_pos.2 p0) b0]
  refine Real.le_sqrt_of_sq_le ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

lemma loc16 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    (∑ i ∈ range (k + 1), (√(p : ℝ))⁻¹ ^ i) ^ 16 ≤ c16 p * p ^ k := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have z0 : 0 ≤ (√(p : ℝ))⁻¹ := by positivity
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have c0 : 0 ≤ c16 p := zero_le_one.trans (one_le_c16 p)
  by_cases h23 : p < 23
  · have key : ∀ b : ℝ, 0 < b → b < 1 → 1 ≤ p * b ^ 2 → ∀ e : ℕ,
        (∀ k < e, (∑ i ∈ range (k + 1), b ^ i) ^ 16 ≤ c16 p * p ^ k) →
        (1 / (1 - b)) ^ 16 ≤ c16 p * p ^ e →
        (∑ i ∈ range (k + 1), (√(p : ℝ))⁻¹ ^ i) ^ 16 ≤ c16 p * p ^ k :=
      fun b b0 b1 hb e h1 h2 => geo_loc z0 (inv_sqrt_le p0 b0 hb) b1 p1 c0 e h1 h2 k
    clear z0 p0 p1 c0
    interval_cases p <;> first
      | exact absurd rfl h2
      | (exfalso; revert hp; norm_num; done)
      | skip
    · refine key (2887 / 5000) (by norm_num) (by norm_num) (by norm_num) 5 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
    · refine key (4473 / 10000) (by norm_num) (by norm_num) (by norm_num) 3 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
    · refine key (189 / 500) (by norm_num) (by norm_num) (by norm_num) 3 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
    · refine key (377 / 1250) (by norm_num) (by norm_num) (by norm_num) 2 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
    · refine key (1387 / 5000) (by norm_num) (by norm_num) (by norm_num) 2 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
    · refine key (1213 / 5000) (by norm_num) (by norm_num) (by norm_num) 2 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
    · refine key (459 / 2000) (by norm_num) (by norm_num) (by norm_num) 2 (fun k hk => ?_)
        (by norm_num [c16])
      interval_cases k <;> norm_num [c16, Finset.sum_range_succ]
  · push Not at h23
    have p23 : (23 : ℝ) ≤ p := by exact_mod_cast h23
    have hc : c16 p = 1 := by
      unfold c16
      repeat rw [ite_eq_right (by omega)]
    rw [hc]
    refine geo_loc z0 (inv_sqrt_le (b := 1043 / 5000) p0 (by norm_num) (by linarith)) (by norm_num)
      p1 zero_le_one 2 (fun k hk => ?_) ?_ k
    · interval_cases k
      · norm_num
      · rw [Finset.sum_range_succ, Finset.sum_range_one, one_mul, pow_one]
        rw [pow_one]; refine le_trans ?_ p23; norm_num
    · rw [one_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) p23 2); norm_num

lemma mult_div (F : ℕ → ℝ) (hmul : ∀ m n : ℕ, m.Coprime n → F (m * n) = F m * F n) (j : ℕ) :
    ∀ m n : ℕ, m.Coprime n → F (m * n) ^ j / ((m * n : ℕ) : ℝ) = F m ^ j / m * (F n ^ j / n) := by
  intro m n h
  rw [hmul m n h, mul_pow]; push_cast
  rw [mul_div_mul_comm]

theorem fs_bound {m : ℕ} (hm : Odd m) : fs m ^ 5 ≤ 1902 * m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have h := mult_bound (fun n => fs n ^ 5 / n) (mult_div fs (fun _ _ h => fs_mul h) 5)
    (by simp [fs_one]) c5 one_le_c5 {3, 5, 7, 11, 13, 17, 19, 23, 29}
    (fun p _ _ hS => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [c5, hS]) (fun p k hp h2 _ => by
        have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
        refine ⟨div_nonneg (pow_nonneg (fs_nonneg _) 5) (by positivity), ?_⟩
        rw [div_le_iff₀ (by exact_mod_cast pow_pos hp.pos k), fs_prime_pow hp]
        push_cast
        exact loc5 hp h2 k) hm
  rw [div_le_iff₀ m0] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ m0.le)
  norm_num [c5]

theorem hs_bound {m : ℕ} (hm : Odd m) : hs m ^ 16 ≤ 1015000000 * m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have h := mult_bound (fun n => hs n ^ 16 / n) (mult_div hs (fun _ _ h => hs_mul h) 16)
    (by simp [hs_one]) c16 one_le_c16 {3, 5, 7, 11, 13, 17, 19}
    (fun p _ _ hS => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [c16, hS]) (fun p k hp h2 _ => by
        have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
        refine ⟨div_nonneg (pow_nonneg (hs_nonneg _) 16) (by positivity), ?_⟩
        rw [div_le_iff₀ (by exact_mod_cast pow_pos hp.pos k), hs_prime_pow hp]
        push_cast
        exact loc16 hp h2 k) hm
  rw [div_le_iff₀ m0] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ m0.le)
  norm_num [c16]

end MixedLow
