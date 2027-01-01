import ReflTiny.Arith
import ReflTiny.Arith9

/-! The arithmetic for a part with three or more bags, all cases together. -/

namespace ReflTiny

set_option maxHeartbeats 2000000 in
/-- What a part with three or more bags can lose. -/
lemma arith {n0 n1 nj ns lam L m W : ℕ} {F0 F1 FJ FS FC : ℚ} (ok : Ok m L W)
    (hj : nj + 2 ≤ L) (hl : lam ≤ 1) (hz : 3 ≤ n0 + n1 + nj + ns + lam)
    (b0 : F0 ≤ -2)
    (b0' : F0 ≤ (1 / 2 - 1 / W) * (2 * (2 * n1 + nj + ns + 4 * lam) + 6 * (L - 1) + 2 * lam) +
      (2 * m - 4) / W - m)
    (b0'' : F0 ≤ (1 / 2 - 1 / W) * (4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2)) + (2 * m - 4) / W - m)
    (b1 : F1 ≤ -2)
    (b1' : F1 ≤ (1 / 2 - 1 / W) * (2 * (2 * n0 + nj + ns + 4 * lam) + 6 * (L - 1) + 2 * lam) +
      (2 * m - 4) / W - m)
    (b1'' : F1 ≤ (1 / 2 - 1 / W) * (4 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 2)) + (2 * m - 4) / W - m)
    (a1 : FJ ≤ (1 / 2 - 1 / W) * (4 * L - 8 + 2 * ns + 8 * lam) + m / W - 2)
    (a1' : FJ ≤ (1 / 2 - 1 / W) * (6 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 3)) + 3 * m / W - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (1 / 2 - 1 / W) * (2 * (2 * n0 + 2 * n1 + 3 * nj + ns + 4 * lam - 1)) + m / W - m)
    (a4 : FC ≤ 2 * (1 / 2 - 1 / W) * (4 * L - 4 + 2 * ns) + 2 * m / W - (n0 + n1) / 2 - nj)
    (a4' : FC ≤ (1 / 2 - 1 / W) * (8 * (2 * n0 + 2 * n1 + 3 * nj + ns)) + 4 * m / W - m) :
    2 * m + n0 * F0 + n1 * F1 + nj * FJ + ns * FS + lam * FC ≤
      lam * cC m L + nj * cT' m L + (n0 + n1) * cP m L + if m < 2 * (n0 + n1) then cB m L else 0 := by
  have p0 : (0 : ℚ) ≤ n0 := by positivity
  have p1 : (0 : ℚ) ≤ n1 := by positivity
  have c0 := mul_le_mul_of_nonneg_left b0 p0
  have c1 := mul_le_mul_of_nonneg_left b1 p1
  have c0' := mul_le_mul_of_nonneg_left b0' p0
  have c1' := mul_le_mul_of_nonneg_left b1' p1
  have c0'' := mul_le_mul_of_nonneg_left b0'' p0
  have c1'' := mul_le_mul_of_nonneg_left b1'' p1
  have hq : 4 * (n0 * n1) ≤ (n0 + n1) * (n0 + n1) := by
    zify; nlinarith [mul_self_nonneg ((n0 : ℤ) - n1)]
  have hq' : (4 * ((n0 * n1 : ℕ) : ℚ)) ≤ ((n0 + n1 : ℕ) : ℚ) * (n0 + n1 : ℕ) := by exact_mod_cast hq
  have t1 : (n0 * F0 + n1 * F1 : ℚ) ≤ -2 * (n0 + n1 : ℕ) := by push_cast; linarith
  have e1 : ((n0 + n1 : ℕ) : ℚ) = n0 + n1 := by push_cast; ring
  have e2 : ((n0 * n1 : ℕ) : ℚ) = n0 * n1 := by push_cast; ring
  rw [show (2 * m + n0 * F0 + n1 * F1 + nj * FJ + ns * FS + lam * FC : ℚ) =
    2 * m + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC by ring, ← e1]
  rcases ok with ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩
  · have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((3 / 8 : ℚ) * (8 * (n0 + n1 : ℕ) + 12 * nj + 4 * ns + 16 * lam - 8) +
        (2 * m - 4) / 8 - m) := by rw [e1]; push_cast at c0'' c1''; linarith
    have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ 8 * (3 / 8 : ℚ) * (n0 * n1 : ℕ) + (n0 + n1 : ℕ) * ((3 / 8 : ℚ) * (6 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 8 - m) := by rw [e1, e2]; push_cast at c0' c1'; linarith
    have t2' : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((3 / 8 : ℚ) * (2 * (n0 + n1 : ℕ) + 6 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 8 - m) := by linarith
    have k1 : FJ ≤ (3 / 8 : ℚ) * (0 + 2 * ns + 8 * lam) + m / 8 - 2 := by push_cast at a1; linarith
    have k1' : FJ ≤ (3 / 8 : ℚ) * (12 * (n0 + n1 : ℕ) + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m := by
      rw [e1]; push_cast at a1'; linarith
    have k2' : FS ≤ (3 / 8 : ℚ) * (4 * (n0 + n1 : ℕ) + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m := by
      rw [e1]; push_cast at a2'; linarith
    have k4 : FC ≤ 2 * (3 / 8 : ℚ) * (4 + 2 * ns) + 2 * m / 8 - (n0 + n1 : ℕ) / 2 - nj := by
      rw [e1]; push_cast at a4; linarith
    have k4' : FC ≤ (3 / 8 : ℚ) * (16 * (n0 + n1 : ℕ) + 24 * nj + 8 * ns) + 4 * m / 8 - m := by
      rw [e1]; push_cast at a4'; linarith
    have key : 2 * (m : ℚ) + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC ≤
        lam * 30 + nj * 15 + (n0 + n1 : ℕ) * (1 / 2)  := by
      skip
      rcases (by omega : 5 ≤ ns ∨ ns ≤ 4) with h5 | h5
      · skip
        exact many2 m1 m2 (by omega) hl (by omega) h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
      rcases (by omega : n0 + n1 ≤ 3 ∨ 4 ≤ n0 + n1) with h3 | h3
      · skip
        exact few2 m1 m2 (by omega) hl (by omega) h3 h5 hq t1 t2 t3 k1 k1' a2 k2' k4 k4'
      · exact pairs2 m1 m2 (by omega) hl (by omega) h3 h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
    refine key.trans (le_of_eq ?_)
    simp [cC, cT', cP, cB]
  · have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((3 / 8 : ℚ) * (8 * (n0 + n1 : ℕ) + 12 * nj + 4 * ns + 16 * lam - 8) +
        (2 * m - 4) / 8 - m) := by rw [e1]; push_cast at c0'' c1''; linarith
    have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ 8 * (3 / 8 : ℚ) * (n0 * n1 : ℕ) + (n0 + n1 : ℕ) * ((3 / 8 : ℚ) * (18 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 8 - m) := by rw [e1, e2]; push_cast at c0' c1'; linarith
    have t2' : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((3 / 8 : ℚ) * (2 * (n0 + n1 : ℕ) + 18 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 8 - m) := by linarith
    have k1 : FJ ≤ (3 / 8 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 8 - 2 := by push_cast at a1; linarith
    have k1' : FJ ≤ (3 / 8 : ℚ) * (12 * (n0 + n1 : ℕ) + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m := by
      rw [e1]; push_cast at a1'; linarith
    have k2' : FS ≤ (3 / 8 : ℚ) * (4 * (n0 + n1 : ℕ) + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m := by
      rw [e1]; push_cast at a2'; linarith
    have k4 : FC ≤ 2 * (3 / 8 : ℚ) * (12 + 2 * ns) + 2 * m / 8 - (n0 + n1 : ℕ) / 2 - nj := by
      rw [e1]; push_cast at a4; linarith
    have k4' : FC ≤ (3 / 8 : ℚ) * (16 * (n0 + n1 : ℕ) + 24 * nj + 8 * ns) + 4 * m / 8 - m := by
      rw [e1]; push_cast at a4'; linarith
    have key : 2 * (m : ℚ) + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC ≤
        lam * (m / 4 + 20) + nj * 15 + (n0 + n1 : ℕ) * (3 / 4)  := by
      skip
      rcases (by omega : 5 ≤ ns ∨ ns ≤ 4) with h5 | h5
      · skip
        exact many4 m1 m2 (by omega) hl (by omega) h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
      rcases (by omega : n0 + n1 ≤ 3 ∨ 4 ≤ n0 + n1) with h3 | h3
      · skip
        exact few4 m1 m2 (by omega) hl (by omega) h3 h5 hq t1 t2 t3 k1 k1' a2 k2' k4 k4'
      · exact pairs4 m1 m2 (by omega) hl (by omega) h3 h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
    refine key.trans (le_of_eq ?_)
    simp [cC, cT', cP, cB, show ¬ m ≤ 58 by omega]
  · have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((5 / 12 : ℚ) * (8 * (n0 + n1 : ℕ) + 12 * nj + 4 * ns + 16 * lam - 8) +
        (2 * m - 4) / 12 - m) := by rw [e1]; push_cast at c0'' c1''; linarith
    have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ 8 * (5 / 12 : ℚ) * (n0 * n1 : ℕ) + (n0 + n1 : ℕ) * ((5 / 12 : ℚ) * (42 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 12 - m) := by rw [e1, e2]; push_cast at c0' c1'; linarith
    have t2' : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((5 / 12 : ℚ) * (2 * (n0 + n1 : ℕ) + 42 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 12 - m) := by linarith
    have k1 : FJ ≤ (5 / 12 : ℚ) * (24 + 2 * ns + 8 * lam) + m / 12 - 2 := by push_cast at a1; linarith
    have k1' : FJ ≤ (5 / 12 : ℚ) * (12 * (n0 + n1 : ℕ) + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 12 - m := by
      rw [e1]; push_cast at a1'; linarith
    have k2' : FS ≤ (5 / 12 : ℚ) * (4 * (n0 + n1 : ℕ) + 6 * nj + 2 * ns + 8 * lam - 2) + m / 12 - m := by
      rw [e1]; push_cast at a2'; linarith
    have k4 : FC ≤ 2 * (5 / 12 : ℚ) * (28 + 2 * ns) + 2 * m / 12 - (n0 + n1 : ℕ) / 2 - nj := by
      rw [e1]; push_cast at a4; linarith
    have k4' : FC ≤ (5 / 12 : ℚ) * (16 * (n0 + n1 : ℕ) + 24 * nj + 8 * ns) + 4 * m / 12 - m := by
      rw [e1]; push_cast at a4'; linarith
    have key : 2 * (m : ℚ) + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC ≤
        lam * 26 + nj * (m / 12 + 10) + (n0 + n1 : ℕ) * (0) + if m < 2 * (n0 + n1) then 50 else 0 := by
      have hB : (0 : ℚ) ≤ if m < 2 * (n0 + n1) then 50 else 0 := by split_ifs <;> norm_num
      rcases (by omega : 5 ≤ ns ∨ ns ≤ 4) with h5 | h5
      · refine le_trans ?_ (le_add_of_nonneg_right hB)
        exact many8 m1 m2 (by omega) hl (by omega) h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
      rcases (by omega : n0 + n1 ≤ 3 ∨ 4 ≤ n0 + n1) with h3 | h3
      · refine le_trans ?_ (le_add_of_nonneg_right hB)
        exact few8 m1 m2 (by omega) hl (by omega) h3 h5 hq t1 t2 t3 k1 k1' a2 k2' k4 k4'
      · exact pairs8 m1 m2 (by omega) hl (by omega) h3 h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
    refine key.trans (le_of_eq ?_)
    simp [cC, cT', cP, cB]

  · have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((7 / 18 : ℚ) * (8 * (n0 + n1 : ℕ) + 12 * nj + 4 * ns + 16 * lam - 8) +
        (2 * m - 4) / 9 - m) := by rw [e1]; push_cast at c0'' c1''; linarith
    have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ 8 * (7 / 18 : ℚ) * (n0 * n1 : ℕ) + (n0 + n1 : ℕ) * ((7 / 18 : ℚ) * (18 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 9 - m) := by rw [e1, e2]; push_cast at c0' c1'; linarith
    have t2' : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((7 / 18 : ℚ) * (2 * (n0 + n1 : ℕ) + 18 + 2 * nj +
        2 * ns + 10 * lam) + (2 * m - 4) / 9 - m) := by linarith
    have k1 : FJ ≤ (7 / 18 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 9 - 2 := by push_cast at a1; linarith
    have k1' : FJ ≤ (7 / 18 : ℚ) * (12 * (n0 + n1 : ℕ) + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 9 - m := by
      rw [e1]; push_cast at a1'; linarith
    have k2' : FS ≤ (7 / 18 : ℚ) * (4 * (n0 + n1 : ℕ) + 6 * nj + 2 * ns + 8 * lam - 2) + m / 9 - m := by
      rw [e1]; push_cast at a2'; linarith
    have k4 : FC ≤ 2 * (7 / 18 : ℚ) * (12 + 2 * ns) + 2 * m / 9 - (n0 + n1 : ℕ) / 2 - nj := by
      rw [e1]; push_cast at a4; linarith
    have k4' : FC ≤ (7 / 18 : ℚ) * (16 * (n0 + n1 : ℕ) + 24 * nj + 8 * ns) + 4 * m / 9 - m := by
      rw [e1]; push_cast at a4'; linarith
    have key : 2 * (m : ℚ) + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC ≤
        lam * 32 + nj * 13 + (n0 + n1 : ℕ) * (1 / 8) + if m < 2 * (n0 + n1) then 22 else 0 := by
      have hB : (0 : ℚ) ≤ if m < 2 * (n0 + n1) then 22 else 0 := by split_ifs <;> norm_num
      rcases (by omega : 5 ≤ ns ∨ ns ≤ 4) with h5 | h5
      · refine le_trans ?_ (le_add_of_nonneg_right hB)
        exact many9 m1 m2 (by omega) hl (by omega) h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
      rcases (by omega : n0 + n1 ≤ 3 ∨ 4 ≤ n0 + n1) with h3 | h3
      · refine le_trans ?_ (le_add_of_nonneg_right hB)
        exact few9 m1 m2 (by omega) hl (by omega) h3 h5 hq t1 t2 t3 k1 k1' a2 k2' k4 k4'
      · exact pairs9 m1 m2 (by omega) hl (by omega) h3 h5 t1 t2' t3 k1 k1' a2 k2' k4 k4'
    refine key.trans (le_of_eq ?_)
    simp [cC, cT', cP, cB, m2]

end ReflTiny
