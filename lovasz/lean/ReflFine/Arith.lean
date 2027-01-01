import Mathlib.Tactic

/-! The arithmetic for a part with three or more bags. -/

namespace ReflFine

set_option maxHeartbeats 2000000 in
/-- Few pairs and few single points. -/
lemma arith_few {p nj ns lam L m : ℕ} {T FJ FS FC : ℚ} (hm : 85 ≤ m) (hL : 18 * L + 21 ≤ m)
    (hj : nj + 2 ≤ L) (hl : lam ≤ 1) (hp : p ≤ 3) (hs : ns ≤ 4) (hz : 3 ≤ p + nj + ns + lam)
    (a0 : T ≤ p * (2 * (2 * p + 3 * nj + ns + 4 * lam - 2) + 18 - m))
    (a3 : T ≤ p * (p + 3 * L + 18 + nj + ns + 4 * lam - m))
    (a1 : FJ ≤ 2 * L + 3 + ns + 4 * lam) (a1' : FJ ≤ 3 * (2 * p + 3 * nj + ns + 4 * lam - 3) + 27 - m)
    (a2 : FS ≤ -m / 2) (a2' : FS ≤ 2 * p + 3 * nj + ns + 4 * lam + 8 - m)
    (a4 : FC ≤ 4 * L + 26 + 2 * ns - p / 2 - nj)
    (a4' : FC ≤ 4 * (2 * p + 3 * nj + ns + 4 * lam - 4) + 36 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * (7 * L + 20) + nj * (2 * L + 5) := by
  have hm' : (85 : ℚ) ≤ m := by exact_mod_cast hm
  have hL' : (18 * L + 21 : ℚ) ≤ m := by exact_mod_cast hL
  have hj' : (nj + 2 : ℚ) ≤ L := by exact_mod_cast hj
  by_cases h3 : nj ≤ 2
  · interval_cases nj <;> interval_cases lam <;> interval_cases p <;> interval_cases ns <;>
      first | omega | (push_cast at *; linarith)
  · have h3' : (3 : ℚ) ≤ nj := by exact_mod_cast (by omega : 3 ≤ nj)
    have b1 := mul_le_mul_of_nonneg_left a1' (show (0 : ℚ) ≤ nj by linarith)
    have b2 : (0 : ℚ) ≤ (nj - 3) * (L - 2 - nj) := mul_nonneg (by linarith) (by linarith)
    have b3 : (0 : ℚ) ≤ (nj - 3) * (m - 18 * L - 21) := mul_nonneg (by linarith) (by linarith)
    have b4 : (0 : ℚ) ≤ (nj - 3) * (nj - 3) := mul_self_nonneg _
    clear hm hL hj h3 hz
    interval_cases lam <;> interval_cases p <;> interval_cases ns <;> push_cast at * <;> linarith

set_option maxHeartbeats 1000000 in
/-- What a part with three or more bags can lose. -/
lemma arith {n0 n1 nj ns lam L m : ℕ} {F0 F1 FJ FS FC : ℚ} (hm : 85 ≤ m) (hL : 18 * L + 21 ≤ m)
    (hj : nj + 2 ≤ L) (hl : lam ≤ 1) (hz : 3 ≤ n0 + n1 + nj + ns + lam)
    (b0 : F0 ≤ -2) (b0' : F0 ≤ 2 * n1 + nj + ns + 4 * lam + 3 * L + 18 - m)
    (b0'' : F0 ≤ 2 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2) + 18 - m)
    (b1 : F1 ≤ -2) (b1' : F1 ≤ 2 * n0 + nj + ns + 4 * lam + 3 * L + 18 - m)
    (b1'' : F1 ≤ 2 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2) + 18 - m)
    (a1 : FJ ≤ 2 * L + 3 + ns + 4 * lam)
    (a1' : FJ ≤ 3 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 3) + 27 - m)
    (a2 : FS ≤ -m / 2) (a2' : FS ≤ 2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam + 8 - m)
    (a4 : FC ≤ 4 * L + 26 + 2 * ns - (n0 + n1) / 2 - nj)
    (a4' : FC ≤ 4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 4) + 36 - m) :
    2 * m + n0 * F0 + n1 * F1 + nj * FJ + ns * FS + lam * FC ≤ lam * (7 * L + 20) + nj * (2 * L + 5) +
      if m < 2 * (n0 + n1) then 6 * (L : ℚ) + 44 else 0 := by
  have hm' : (85 : ℚ) ≤ m := by exact_mod_cast hm
  have hL' : (18 * L + 21 : ℚ) ≤ m := by exact_mod_cast hL
  have hj' : (nj + 2 : ℚ) ≤ L := by exact_mod_cast hj
  have p0 : (0 : ℚ) ≤ n0 := by positivity
  have p1 : (0 : ℚ) ≤ n1 := by positivity
  have j0 : (0 : ℚ) ≤ nj := by positivity
  have s0 : (0 : ℚ) ≤ ns := by positivity
  have c0 := mul_le_mul_of_nonneg_left b0 p0
  have c1 := mul_le_mul_of_nonneg_left b1 p1
  have c0' := mul_le_mul_of_nonneg_left b0' p0
  have c1' := mul_le_mul_of_nonneg_left b1' p1
  have c0'' := mul_le_mul_of_nonneg_left b0'' p0
  have c1'' := mul_le_mul_of_nonneg_left b1'' p1
  -- the pairs together
  have t1 : (n0 * F0 + n1 * F1 : ℚ) ≤ -2 * (n0 + n1 : ℕ) := by push_cast; linarith
  have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) *
      ((n0 + n1 : ℕ) + 3 * L + 18 + nj + ns + 4 * lam - m) := by
    push_cast; nlinarith [sq_nonneg (n0 - n1 : ℚ)]
  have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) *
      (2 * (2 * (n0 + n1 : ℕ) + 3 * nj + ns + 4 * lam - 2) + 18 - m) := by
    push_cast; linarith
  have a1' : FJ ≤ 3 * (2 * (n0 + n1 : ℕ) + 3 * nj + ns + 4 * lam - 3) + 27 - m := by
    push_cast; linarith
  have a2' : FS ≤ 2 * (n0 + n1 : ℕ) + 3 * nj + ns + 4 * lam + 8 - m := by push_cast; linarith
  have a4 : FC ≤ 4 * L + 26 + 2 * ns - (n0 + n1 : ℕ) / 2 - nj := by push_cast; linarith
  have a4' : FC ≤ 4 * (2 * (n0 + n1 : ℕ) + 3 * nj + ns + 4 * lam - 4) + 36 - m := by
    push_cast; linarith
  rw [show (2 * m + n0 * F0 + n1 * F1 + nj * FJ + ns * FS + lam * FC : ℚ) =
    2 * m + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC by ring]
  generalize (n0 * F0 + n1 * F1 : ℚ) = T at *
  generalize n0 + n1 = p at *
  clear c0 c1 c0' c1' c0'' c1'' b0 b0' b0'' b1 b1' b1'' p0 p1
  have q0 : (0 : ℚ) ≤ p := by positivity
  have G0 : (0 : ℚ) ≤ if m < 2 * p then 6 * (L : ℚ) + 44 else 0 := by split_ifs <;> positivity
  have d1 := mul_le_mul_of_nonneg_left a1 j0
  have d2 := mul_le_mul_of_nonneg_left a2 s0
  have d3 : (0 : ℚ) ≤ ns * (L - 2 - nj) := mul_nonneg s0 (by linarith)
  have d4 : (0 : ℚ) ≤ ns * (m - 18 * L - 21) := mul_nonneg s0 (by linarith)
  have d5 : (0 : ℚ) ≤ ns * (m - 85) := mul_nonneg s0 (by linarith)
  by_cases h5 : 5 ≤ ns
  · have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
    have d6 : (0 : ℚ) ≤ (ns - 5) * (m / 2 - L - 2) := mul_nonneg (by linarith) (by linarith)
    interval_cases lam <;> push_cast at * <;> linarith
  by_cases h3 : p ≤ 3
  · have := arith_few hm hL hj hl h3 (by omega) (by omega) t3 t2 a1 a1' a2 a2' a4 a4'
    linarith
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
  have h5' : (ns : ℚ) ≤ 4 := by exact_mod_cast (by omega : ns ≤ 4)
  by_cases h6 : p + (3 * L + 18 + nj + ns + 4 * lam) + 4 ≤ m
  · have h6' : (p + (3 * L + 18 + nj + ns + 4 * lam) + 4 : ℚ) ≤ m := by exact_mod_cast h6
    have d6 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h6')
    interval_cases lam <;> push_cast at * <;> linarith
  · have h6' : (m + 1 : ℚ) ≤ p + (3 * L + 18 + nj + ns + 4 * lam) + 4 := by
      exact_mod_cast (by omega : m + 1 ≤ p + (3 * L + 18 + nj + ns + 4 * lam) + 4)
    have h7 : m < 2 * p := by omega
    have h7' : (m : ℚ) < 2 * p := by exact_mod_cast h7
    rw [ite_eq_left h7]
    interval_cases lam <;> push_cast at * <;> linarith

end ReflFine
