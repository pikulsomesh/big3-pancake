import DenseSharp.AlgMult

/-! Bounds for `HM` and `HP` at prime powers from checked integer inequalities, and the
resulting bounds `HM m ≤ CM`, `HP m ≤ CP` for odd `m`. -/

namespace DenseSharp

open Finset

/-- `Σ_{i<k} b^i a^(k-i)`. -/
def nsum (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => a * (nsum a b k + b ^ k)

/-- `qd a^k ((b/a)^k + (qn/qd) Σ_{i<k} (b/a)^i)`. -/
def nnu (a b qn qd k : ℕ) : ℕ := qd * b ^ k + qn * nsum a b k

/-- The check at one exponent `k`. -/
def chkE (kt j a b qn qd cn cd k : ℕ) : Bool :=
  Nat.ble (cd * (k / 2 + 1) ^ kt * nnu a b qn qd k ^ 5 * b ^ (j * k))
    (cn * (qd * a ^ k) ^ 5 * a ^ (j * k))

/-- The check for all exponents: exponents below `e1` one by one, then a tail bound. -/
def chk (kt j a b qn qd e1 cn cd : ℕ) : Bool :=
  Nat.blt b a && Nat.ble ((e1 + 3) ^ kt * b ^ j) ((e1 + 2) ^ kt * a ^ j) &&
  Nat.ble (cd * (e1 + 2) ^ kt * (b ^ e1 * qd * (a - b) + qn * a ^ (e1 + 1)) ^ 5 * b ^ (j * e1))
    (cn * 2 ^ kt * (a ^ e1 * qd * (a - b)) ^ 5 * a ^ (j * e1)) &&
  (List.range e1).all (chkE kt j a b qn qd cn cd)

lemma nsum_eq (a b : ℕ) (ha : 0 < a) (k : ℕ) :
    (nsum a b k : ℝ) = (a : ℝ) ^ k * ∑ i ∈ range k, ((b : ℝ) / a) ^ i := by
  have a0 : (a : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [nsum]
  | succ k ih =>
    rw [nsum, Finset.sum_range_succ]
    push_cast
    rw [ih, div_pow]
    field_simp
    ring

lemma hloc_mono (kt j : ℕ) {z z' q q' : ℝ} (z0 : 0 ≤ z) (zz : z ≤ z') (q0 : 0 ≤ q) (qq : q ≤ q')
    (k : ℕ) : hloc kt j z q k ≤ hloc kt j z' q' k := by
  unfold hloc
  have : ∑ i ∈ range k, z ^ i ≤ ∑ i ∈ range k, z' ^ i :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ z0 zz i
  have s0 : 0 ≤ ∑ i ∈ range k, z ^ i := Finset.sum_nonneg fun i _ => pow_nonneg z0 i
  have q0' : 0 ≤ q' := q0.trans qq
  have z0' : 0 ≤ z' := z0.trans zz
  have s0' : 0 ≤ ∑ i ∈ range k, z' ^ i := Finset.sum_nonneg fun i _ => pow_nonneg z0' i
  have b0 : 0 ≤ ((k / 2 + 1 : ℕ) : ℝ) ^ kt * (z' ^ k + q' * ∑ i ∈ range k, z' ^ i) ^ 5 := by
    positivity
  gcongr

lemma hloc_rat (kt j a b qn qd k : ℕ) (ha : 0 < a) (hqd : 0 < qd) :
    hloc kt j ((b : ℝ) / a) ((qn : ℝ) / qd) k =
      ((k / 2 + 1 : ℕ) : ℝ) ^ kt * (nnu a b qn qd k : ℝ) ^ 5 * (b : ℝ) ^ (j * k) /
        (((qd : ℝ) * (a : ℝ) ^ k) ^ 5 * (a : ℝ) ^ (j * k)) := by
  have a0 : (a : ℝ) ≠ 0 := by positivity
  have q0 : (qd : ℝ) ≠ 0 := by positivity
  have key : ((b : ℝ) / a) ^ k + (qn : ℝ) / qd * ∑ i ∈ range k, ((b : ℝ) / a) ^ i =
      (nnu a b qn qd k : ℝ) / (qd * (a : ℝ) ^ k) := by
    unfold nnu
    push_cast
    rw [nsum_eq a b ha k]
    set S := ∑ i ∈ range k, ((b : ℝ) / a) ^ i
    rw [div_pow]
    field_simp
  unfold hloc
  rw [key, div_pow, div_pow]
  field_simp

lemma ratio_step (kt j e1 a b : ℕ) (ha : 0 < a) (hr : (e1 + 3) ^ kt * b ^ j ≤ (e1 + 2) ^ kt * a ^ j)
    {z : ℝ} (z0 : 0 ≤ z) (zb : z ≤ (b : ℝ) / a) :
    ∀ k, e1 ≤ k → ((k : ℝ) + 2) ^ kt * z ^ (j * k) ≤ ((e1 : ℝ) + 2) ^ kt * z ^ (j * e1) := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hr' : ((e1 : ℝ) + 3) ^ kt * z ^ j ≤ ((e1 : ℝ) + 2) ^ kt := by
    have h1 : ((e1 : ℝ) + 3) ^ kt * (b : ℝ) ^ j ≤ ((e1 : ℝ) + 2) ^ kt * (a : ℝ) ^ j := by
      exact_mod_cast hr
    have h2 : z ^ j ≤ ((b : ℝ) / a) ^ j := pow_le_pow_left₀ z0 zb j
    rw [div_pow, le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ ((e1 : ℝ) + 3) ^ kt := by positivity
    have h4 : 0 < (a : ℝ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    nlinarith
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have e2 : (0 : ℝ) < (e1 : ℝ) + 2 := by positivity
    have c1 : ((k : ℝ) + 3) * ((e1 : ℝ) + 2) ≤ ((e1 : ℝ) + 3) * ((k : ℝ) + 2) := by
      have : (e1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have c2 : (((k : ℝ) + 3) * ((e1 : ℝ) + 2)) ^ kt ≤ (((e1 : ℝ) + 3) * ((k : ℝ) + 2)) ^ kt :=
      pow_le_pow_left₀ (by positivity) c1 kt
    rw [mul_pow, mul_pow] at c2
    have step : ((k : ℝ) + 3) ^ kt * z ^ j ≤ ((k : ℝ) + 2) ^ kt := by
      have zj : 0 ≤ z ^ j := pow_nonneg z0 j
      have h5 : ((k : ℝ) + 3) ^ kt * z ^ j * ((e1 : ℝ) + 2) ^ kt ≤
          ((e1 : ℝ) + 3) ^ kt * z ^ j * ((k : ℝ) + 2) ^ kt := by
        have := mul_le_mul_of_nonneg_right c2 zj
        nlinarith
      have h6 : ((e1 : ℝ) + 3) ^ kt * z ^ j * ((k : ℝ) + 2) ^ kt ≤
          ((e1 : ℝ) + 2) ^ kt * ((k : ℝ) + 2) ^ kt :=
        mul_le_mul_of_nonneg_right hr' (by positivity)
      have h7 := h5.trans h6
      rw [mul_comm (((e1 : ℝ) + 2) ^ kt)] at h7
      exact le_of_mul_le_mul_right h7 (by positivity)
    push_cast
    calc ((k : ℝ) + 1 + 2) ^ kt * z ^ (j * (k + 1))
        = (((k : ℝ) + 3) ^ kt * z ^ j) * z ^ (j * k) := by
          rw [show (k : ℝ) + 1 + 2 = k + 3 by ring, mul_add, mul_one, pow_add]; ring
      _ ≤ ((k : ℝ) + 2) ^ kt * z ^ (j * k) := by gcongr
      _ ≤ _ := ih

theorem chk_sound {kt j a b qn qd e1 cn cd : ℕ} (h : chk kt j a b qn qd e1 cn cd = true)
    (hcd : 0 < cd) (hqd : 0 < qd) {z q : ℝ} (z0 : 0 ≤ z) (zb : z ≤ (b : ℝ) / a) (q0 : 0 ≤ q)
    (qb : q ≤ (qn : ℝ) / qd) (k : ℕ) : hloc kt j z q k ≤ (cn : ℝ) / cd := by
  simp only [chk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hab, hr⟩, ht⟩, hE⟩ := h
  have ha : 0 < a := by omega
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have cd0 : (0 : ℝ) < cd := by exact_mod_cast hcd
  have qd0 : (0 : ℝ) < qd := by exact_mod_cast hqd
  have z1 : z < 1 := zb.trans_lt (by rw [div_lt_one a0]; exact_mod_cast hab)
  by_cases hk : k < e1
  · refine (hloc_mono kt j z0 zb q0 qb k).trans ?_
    have h1 := hE k hk
    simp only [chkE, Nat.ble_eq] at h1
    rw [hloc_rat kt j a b qn qd k ha hqd, div_le_div_iff₀ (by positivity) cd0]
    have h2 : ((cd * (k / 2 + 1) ^ kt * nnu a b qn qd k ^ 5 * b ^ (j * k) : ℕ) : ℝ) ≤
        ((cn * (qd * a ^ k) ^ 5 * a ^ (j * k) : ℕ) : ℝ) := by exact_mod_cast h1
    simp only [Nat.cast_mul, Nat.cast_pow] at h2
    linarith
  · push Not at hk
    -- the tail
    have g1 : z ^ k + q * ∑ i ∈ range k, z ^ i ≤ z ^ e1 + q / (1 - z) := by
      have s1 : (∑ i ∈ range k, z ^ i) * (1 - z) = 1 - z ^ k := geom_sum_mul_neg z k
      have s2 : ∑ i ∈ range k, z ^ i ≤ 1 / (1 - z) := by
        rw [le_div_iff₀ (by linarith), s1]
        have := pow_nonneg z0 k
        linarith
      have s3 : z ^ k ≤ z ^ e1 := pow_le_pow_of_le_one z0 z1.le hk
      have s4 : q * ∑ i ∈ range k, z ^ i ≤ q * (1 / (1 - z)) := mul_le_mul_of_nonneg_left s2 q0
      rw [mul_one_div] at s4
      linarith
    have g2 : (((k / 2 + 1 : ℕ) : ℝ)) ≤ ((k : ℝ) + 2) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (k / 2 + 1) * 2 ≤ k + 2 := by omega
      exact_mod_cast this
    have g3 := ratio_step kt j e1 a b ha hr z0 zb k hk
    have n0 : 0 ≤ z ^ k + q * ∑ i ∈ range k, z ^ i :=
      add_nonneg (pow_nonneg z0 k) (mul_nonneg q0 (Finset.sum_nonneg fun i _ => pow_nonneg z0 i))
    have step1 : hloc kt j z q k ≤
        (((e1 : ℝ) + 2) / 2) ^ kt * (z ^ e1 + q / (1 - z)) ^ 5 * z ^ (j * e1) := by
      unfold hloc
      calc ((k / 2 + 1 : ℕ) : ℝ) ^ kt * (z ^ k + q * ∑ i ∈ range k, z ^ i) ^ 5 * z ^ (j * k)
          ≤ (((k : ℝ) + 2) / 2) ^ kt * (z ^ e1 + q / (1 - z)) ^ 5 * z ^ (j * k) := by
            gcongr
        _ = (z ^ e1 + q / (1 - z)) ^ 5 * (((k : ℝ) + 2) ^ kt * z ^ (j * k)) / 2 ^ kt := by
            rw [div_pow]; ring
        _ ≤ (z ^ e1 + q / (1 - z)) ^ 5 * (((e1 : ℝ) + 2) ^ kt * z ^ (j * e1)) / 2 ^ kt := by
            gcongr
        _ = _ := by rw [div_pow]; ring
    refine step1.trans ?_
    have ba1 : (b : ℝ) / a < 1 := by rw [div_lt_one a0]; exact_mod_cast hab
    have step2 : (((e1 : ℝ) + 2) / 2) ^ kt * (z ^ e1 + q / (1 - z)) ^ 5 * z ^ (j * e1) ≤
        (((e1 : ℝ) + 2) / 2) ^ kt * (((b : ℝ) / a) ^ e1 + ((qn : ℝ) / qd) / (1 - (b : ℝ) / a)) ^ 5 *
          ((b : ℝ) / a) ^ (j * e1) := by
      have w1 : z ^ e1 + q / (1 - z) ≤ ((b : ℝ) / a) ^ e1 + ((qn : ℝ) / qd) / (1 - (b : ℝ) / a) := by
        gcongr
      have w0 : 0 ≤ z ^ e1 + q / (1 - z) :=
        add_nonneg (pow_nonneg z0 _) (div_nonneg q0 (by linarith))
      gcongr
    refine step2.trans ?_
    have bab : (b : ℝ) < a := by exact_mod_cast hab
    have e : (((e1 : ℝ) + 2) / 2) ^ kt * (((b : ℝ) / a) ^ e1 + ((qn : ℝ) / qd) / (1 - (b : ℝ) / a)) ^ 5 *
        ((b : ℝ) / a) ^ (j * e1) =
        ((e1 : ℝ) + 2) ^ kt * ((b : ℝ) ^ e1 * qd * ((a : ℝ) - b) + qn * (a : ℝ) ^ (e1 + 1)) ^ 5 *
          (b : ℝ) ^ (j * e1) / (2 ^ kt * ((a : ℝ) ^ e1 * qd * ((a : ℝ) - b)) ^ 5 * (a : ℝ) ^ (j * e1)) := by
      have amb : (a : ℝ) - b ≠ 0 := by linarith
      have h1 : ((b : ℝ) / a) ^ e1 + ((qn : ℝ) / qd) / (1 - (b : ℝ) / a) =
          ((b : ℝ) ^ e1 * qd * ((a : ℝ) - b) + qn * (a : ℝ) ^ (e1 + 1)) /
            ((a : ℝ) ^ e1 * qd * ((a : ℝ) - b)) := by
        have h2 : 1 - (b : ℝ) / a = ((a : ℝ) - b) / a := by field_simp
        rw [h2, div_pow]
        field_simp
        ring
      rw [h1, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm]
    have amb : (0 : ℝ) < (a : ℝ) - b := by linarith
    rw [e, div_le_div_iff₀ (by positivity) cd0]
    have h2 : ((cd * (e1 + 2) ^ kt * (b ^ e1 * qd * (a - b) + qn * a ^ (e1 + 1)) ^ 5 * b ^ (j * e1) : ℕ) : ℝ) ≤
        ((cn * 2 ^ kt * (a ^ e1 * qd * (a - b)) ^ 5 * a ^ (j * e1) : ℕ) : ℝ) := by exact_mod_cast ht
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hab.le, Nat.cast_ofNat] at h2
    linarith

/-- `z = p^(-1/5) ≤ b/a` if `a⁵ ≤ p b⁵`. -/
lemma zp_le {p a b : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (h : a ^ 5 ≤ p * b ^ 5) :
    zp p ≤ (b : ℝ) / a := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  set y := (p : ℝ) ^ (1 / 5 : ℝ) with hy
  have y0 : 0 < y := by positivity
  have y5 : y ^ 5 = p := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul p0.le]; norm_num
  have hz : zp p = 1 / y := by
    simp only [zp, hy, Real.rpow_neg p0.le, one_div]
  have h1 : ((a : ℝ) / b) ^ 5 ≤ y ^ 5 := by
    rw [y5, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast h
  have h2 : (a : ℝ) / b ≤ y := le_of_pow_le_pow_left₀ (by norm_num) y0.le h1
  rw [hz, one_div_le (y0) (by positivity), one_div_div]
  exact h2

end DenseSharp
