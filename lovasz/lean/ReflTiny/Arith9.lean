import ReflTiny.Sys

/-! The arithmetic for a part with three or more bags, for `L = 4` and `51 ≤ m ≤ 58`. -/

namespace ReflTiny

set_option maxHeartbeats 4000000 in
/-- Few bags, `L = 4`, `m ≤ 58`. -/
lemma few9 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 51 ≤ m) (m2 : m ≤ 58) (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : p ≤ 3) (h5 : ns ≤ 4) {q : ℕ} (hq : 4 * q ≤ p * p)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ 8 * (7/18 : ℚ) * q + p * ((7/18 : ℚ) * (18 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 9 - m))
    (t3 : T ≤ p * ((7/18 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 9 - m))
    (a1 : FJ ≤ (7/18 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 9 - 2)
    (a1' : FJ ≤ (7/18 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 9 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (7/18 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 9 - m)
    (a4 : FC ≤ 2 * (7/18 : ℚ) * (12 + 2 * ns) + 2 * m / 9 - p / 2 - nj)
    (a4' : FC ≤ (7/18 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 9 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 32 + nj * 13 + p * (1 / 8) := by
  have m1' : (51 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 58 := by exact_mod_cast m2
  have hq2 : q ≤ 2 := by
    have := Nat.mul_le_mul h3 h3
    omega
  interval_cases lam <;> interval_cases nj <;> interval_cases p <;> interval_cases ns <;>
    first | omega | (interval_cases q <;> first | omega | (push_cast at *; linarith))

set_option maxHeartbeats 4000000 in
/-- Many single points, `L = 4`, `m ≤ 58`. -/
lemma many9 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 51 ≤ m) (m2 : m ≤ 58) (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h5 : 5 ≤ ns)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((7/18 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 9 - m))
    (t3 : T ≤ p * ((7/18 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 9 - m))
    (a1 : FJ ≤ (7/18 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 9 - 2)
    (a1' : FJ ≤ (7/18 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 9 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (7/18 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 9 - m)
    (a4 : FC ≤ 2 * (7/18 : ℚ) * (12 + 2 * ns) + 2 * m / 9 - p / 2 - nj)
    (a4' : FC ≤ (7/18 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 9 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 32 + nj * 13 + p * (1 / 8) := by
  have m1' : (51 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 58 := by exact_mod_cast m2
  have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
  have p0 : (0 : ℚ) ≤ p := by positivity
  have d2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℚ) ≤ ns by positivity)
  have d6 : (0 : ℚ) ≤ (ns - 5) * (m - 51) := mul_nonneg (by linarith) (by linarith)
  clear t2 t3 a1' a2' a4'
  interval_cases lam <;> interval_cases nj <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Many pairs, `L = 4`, `m ≤ 58`. -/
lemma pairs9 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 51 ≤ m) (m2 : m ≤ 58) (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : 4 ≤ p) (h5 : ns ≤ 4)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((7/18 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 9 - m))
    (t3 : T ≤ p * ((7/18 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 9 - m))
    (a1 : FJ ≤ (7/18 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 9 - 2)
    (a1' : FJ ≤ (7/18 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 9 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (7/18 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 9 - m)
    (a4 : FC ≤ 2 * (7/18 : ℚ) * (12 + 2 * ns) + 2 * m / 9 - p / 2 - nj)
    (a4' : FC ≤ (7/18 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 9 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 32 + nj * 13 + p * (1 / 8) + if m < 2 * p then 22 else 0 := by
  have m1' : (51 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 58 := by exact_mod_cast m2
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast h3
  have d8 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 m1')
  clear t3 a1' a2' a4'
  by_cases h6 : p + 12 + nj + ns + 5 * lam ≤ m + 1
  · have h6' : (p + 12 + nj + ns + 5 * lam : ℚ) ≤ m + 1 := by exact_mod_cast h6
    have d6 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h6')
    by_cases h7 : m < 2 * p
    · rw [if_pos h7]
      have h7' : (m : ℚ) < 2 * p := by exact_mod_cast h7
      clear h7 h6
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
    · rw [if_neg h7]
      have h7' : (2 * p : ℚ) ≤ m := by exact_mod_cast not_lt.1 h7
      have d7 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h7')
      clear h7 h6
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
  · have h6' : (m + 2 : ℚ) ≤ p + 12 + nj + ns + 5 * lam := by exact_mod_cast (by omega : m + 2 ≤ p + 12 + nj + ns + 5 * lam)
    rw [if_pos (by omega)]
    clear h6 t2
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith

end ReflTiny
