import Mathlib.Tactic

/-! The arithmetic for a part with three or more bags, if the bands leave `3L + 35` points at a pole free. -/

namespace ReflCore

set_option maxHeartbeats 4000000 in
/-- What a part with three or more bags can lose. The number of pairs is `p`. -/
lemma arith_wide {p nj ns lam L m : ℕ} {T FJ FS FC : ℚ} (hm : 1000 ≤ m) (hL28 : 28 ≤ L) (hL : 20 * L + 21 ≤ m)
    (hj : nj + 2 ≤ L) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (hw : p + 2 * nj + 3 * L + 35 ≤ m)
    (b0 : T ≤ -2 * p) (b1 : T ≤ p * (p + 3 * L + 18 + nj + ns + 4 * lam - m))
    (b2 : T ≤ p * (2 * (2 * p + 3 * nj + ns + 4 * lam - 2) + 18 - m))
    (a1 : FJ ≤ 2 * L + 3 + ns + 4 * lam)
    (a1' : FJ ≤ 3 * (2 * p + 3 * nj + ns + 4 * lam - 3) + 27 - m)
    (a2 : FS ≤ -m / 2) (a2' : FS ≤ 2 * p + 3 * nj + ns + 4 * lam + 8 - m)
    (a4 : FC ≤ 4 * L + 26 + 2 * ns - p / 2 - nj)
    (a4' : FC ≤ 4 * (2 * p + 3 * nj + ns + 4 * lam - 4) + 36 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * (7 * L + 20) := by
  have hm' : (1000 : ℚ) ≤ m := by exact_mod_cast hm
  have hL28' : (28 : ℚ) ≤ L := by exact_mod_cast hL28
  have hL' : (20 * L + 21 : ℚ) ≤ m := by exact_mod_cast hL
  have hj' : (nj + 2 : ℚ) ≤ L := by exact_mod_cast hj
  have hw' : (p + 2 * nj + 3 * L + 35 : ℚ) ≤ m := by exact_mod_cast hw
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ nj := by positivity
  have s0 : (0 : ℚ) ≤ ns := by positivity
  have l0 : (0 : ℚ) ≤ lam := by positivity
  have l1 : (lam : ℚ) ≤ 1 := by exact_mod_cast hl
  have L0 : (0 : ℚ) ≤ L := by linarith
  -- the special bag
  have c1 : lam * FC ≤ lam * (7 * L + 20) + 2 * ns := by
    have h1 := mul_le_mul_of_nonneg_left a4 l0
    have h2 : (lam : ℚ) * (4 * L + 26 + 2 * ns - p / 2 - nj) ≤ lam * (7 * L + 20 + 2 * ns) :=
      mul_le_mul_of_nonneg_left (by linarith) l0
    have h3 : (lam : ℚ) * (2 * ns) ≤ 1 * (2 * ns) := mul_le_mul_of_nonneg_right l1 (by linarith)
    linarith
  have d2 := mul_le_mul_of_nonneg_left a2 s0
  have d1 := mul_le_mul_of_nonneg_left a1 j0
  have d1' := mul_le_mul_of_nonneg_left a1' j0
  by_cases hX : 3 * (2 * p + 3 * nj + ns + 4 * lam) + 18 ≤ m
  · -- every bag pays
    have hX' : (3 * (2 * p + 3 * nj + ns + 4 * lam) + 18 : ℚ) ≤ m := by exact_mod_cast hX
    have t1 : T ≤ p * (-(m / 3) + 2) := b2.trans (mul_le_mul_of_nonneg_left (by linarith) p0)
    have f1 : nj * FJ ≤ 0 := d1'.trans (mul_nonpos_of_nonneg_of_nonpos j0 (by linarith))
    by_cases h5 : 5 ≤ ns
    · have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
      nlinarith
    have h5' : (ns : ℚ) ≤ 4 := by exact_mod_cast (by omega : ns ≤ 4)
    by_cases h7 : 7 ≤ p
    · have h7' : (7 : ℚ) ≤ p := by exact_mod_cast h7
      nlinarith
    have h7' : (p : ℚ) ≤ 6 := by exact_mod_cast (by omega : p ≤ 6)
    by_cases h9 : 9 ≤ nj
    · have h9' : (9 : ℚ) ≤ nj := by exact_mod_cast h9
      have : nj * FJ ≤ nj * (-(m / 4)) := d1'.trans (mul_le_mul_of_nonneg_left (by linarith) j0)
      nlinarith
    have hm2 : (1000 : ℚ) ≤ m := hm'
    have e1 : (2 * p + 3 * nj + ns + 4 * lam : ℚ) ≤ 44 := by
      exact_mod_cast (by omega : 2 * p + 3 * nj + ns + 4 * lam ≤ 44)
    have q1 : T ≤ p * (196 - m) := b2.trans (mul_le_mul_of_nonneg_left (by linarith) p0)
    have q2 : nj * FJ ≤ nj * (196 - m) := d1'.trans (mul_le_mul_of_nonneg_left (by linarith) j0)
    have q3 : ns * FS ≤ ns * (196 - m) := mul_le_mul_of_nonneg_left (by linarith) s0
    have q4 : lam * FC ≤ lam * (196 - m) := mul_le_mul_of_nonneg_left (by linarith) l0
    have hz' : (3 : ℚ) ≤ p + nj + ns + lam := by exact_mod_cast hz
    have q5 := mul_le_mul_of_nonneg_right hz' (show (0 : ℚ) ≤ m - 196 by linarith)
    have q6 : (0 : ℚ) ≤ lam * (7 * L + 20) := by positivity
    linarith
  · have hY : (m + 1 : ℚ) ≤ 3 * (2 * p + 3 * nj + ns + 4 * lam) + 18 := by
      exact_mod_cast (by omega : m + 1 ≤ 3 * (2 * p + 3 * nj + ns + 4 * lam) + 18)
    by_cases hs : 18 + nj ≤ 3 * ns
    · -- many single points
      have hs' : (18 + nj : ℚ) ≤ 3 * ns := by exact_mod_cast hs
      have e1 := mul_le_mul_of_nonneg_right hs' (show (0 : ℚ) ≤ m / 2 - nj - 2 by linarith)
      have e2 : (nj : ℚ) * (4 * lam) ≤ nj * 4 := mul_le_mul_of_nonneg_left (by linarith) j0
      have e3 : (0 : ℚ) ≤ nj * (m / 2 - nj - 2 - (9 * L + 10)) + nj * 12 := by nlinarith
      nlinarith
    have hs' : (3 * ns : ℚ) ≤ 17 + nj := by exact_mod_cast (by omega : 3 * ns ≤ 17 + nj)
    have g1 : nj * FJ ≤ nj * (4 * L) := by
      refine d1.trans (mul_le_mul_of_nonneg_left ?_ j0)
      linarith
    have g2 : ns * FS ≤ 0 := d2.trans (by nlinarith)
    by_cases h3 : 3 * p ≤ m
    · have h3' : (3 * p : ℚ) ≤ m := by exact_mod_cast h3
      have t1 : T ≤ p * (-(2 * m / 5)) := b1.trans (mul_le_mul_of_nonneg_left (by linarith) p0)
      have p1 : (m / 12 : ℚ) - 8 ≤ p := by linarith
      have t2 : (p : ℚ) * (-(2 * m / 5)) ≤ (m / 12 - 8) * (-(2 * m / 5)) :=
        mul_le_mul_of_nonpos_right p1 (by linarith)
      have t3 : (nj * (4 * L) : ℚ) ≤ m / 20 * (m / 5) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      nlinarith
    · have h3' : (m : ℚ) ≤ 3 * p := by exact_mod_cast (by omega : m ≤ 3 * p)
      have t1 : T ≤ p * (-(2 / 3 * nj + 7)) := b1.trans (mul_le_mul_of_nonneg_left (by linarith) p0)
      have t2 := mul_le_mul_of_nonneg_right h3' (show (0 : ℚ) ≤ 2 / 3 * nj + 7 by positivity)
      have t3 := mul_le_mul_of_nonneg_left hL' j0
      nlinarith

end ReflCore
