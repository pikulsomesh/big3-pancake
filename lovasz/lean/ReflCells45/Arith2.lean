import ReflCells45.Arith

/-! The arithmetic for a part with three or more bags, all cases together. -/

namespace ReflCells45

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
      (lam * cC m L + nj * cT' m L + (n0 + n1) * cP m L + if m < 2 * (n0 + n1) then cB m L else 0) + bt m W := by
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
  obtain ⟨rfl, rfl | rfl, rfl⟩ := ok
  · have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((5 / 12 : ℚ) * (8 * (n0 + n1 : ℕ) + 12 * nj + 4 * ns + 16 * lam - 8) +
        86 / 12 - 45) := by rw [e1]; push_cast at c0'' c1''; linarith
    have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ 8 * (5 / 12 : ℚ) * (n0 * n1 : ℕ) + (n0 + n1 : ℕ) * ((5 / 12 : ℚ) * (18 + 2 * nj +
        2 * ns + 10 * lam) + 86 / 12 - 45) := by rw [e1, e2]; push_cast at c0' c1'; linarith
    have t2' : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((5 / 12 : ℚ) * (2 * (n0 + n1 : ℕ) + 18 + 2 * nj +
        2 * ns + 10 * lam) + 86 / 12 - 45) := by linarith
    have k1 : FJ ≤ (5 / 12 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 12 - 2 := by push_cast at a1; linarith
    have k1' : FJ ≤ (5 / 12 : ℚ) * (12 * (n0 + n1 : ℕ) + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 12 - 45 := by
      rw [e1]; push_cast at a1'; linarith
    have k2 : FS ≤ -45 / 2 := by push_cast at a2; linarith
    have k2' : FS ≤ (5 / 12 : ℚ) * (4 * (n0 + n1 : ℕ) + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 12 - 45 := by
      rw [e1]; push_cast at a2'; linarith
    have k4 : FC ≤ 2 * (5 / 12 : ℚ) * (12 + 2 * ns) + 90 / 12 - (n0 + n1 : ℕ) / 2 - nj := by
      rw [e1]; push_cast at a4; linarith
    have k4' : FC ≤ (5 / 12 : ℚ) * (16 * (n0 + n1 : ℕ) + 24 * nj + 8 * ns) + 180 / 12 - 45 := by
      rw [e1]; push_cast at a4'; linarith
    have key : 90 + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC ≤
        lam * 18 + nj * 15 + (if 45 < 2 * (n0 + n1) then 22 else 0) := by
      have hB : (0 : ℚ) ≤ if 45 < 2 * (n0 + n1) then 22 else 0 := by split_ifs <;> norm_num
      rcases (by omega : 5 ≤ ns ∨ ns ≤ 4) with h5 | h5
      · have := many12 (by omega) hl h5 t1 t2' t3 k1 k1' k2 k2' k4 k4'
        linarith
      rcases (by omega : n0 + n1 ≤ 3 ∨ 4 ≤ n0 + n1) with h3 | h3
      · have := few12 (by omega) hl (by omega) h3 h5 hq t2 t1 t2' t3 k1 k1' k2 k2' k4 k4'
        linarith
      · exact pairs12 (by omega) hl h3 h5 t1 t2' t3 k1 k1' k2 k2' k4 k4'
    refine (le_of_eq (by norm_num)).trans (key.trans (le_of_eq ?_))
    simp [cC, cT', cP, cB, bt]
  · have t3 : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((1 / 6 : ℚ) * (8 * (n0 + n1 : ℕ) + 12 * nj + 4 * ns + 16 * lam - 8) +
        86 / 3 - 45) := by rw [e1]; push_cast at c0'' c1''; linarith
    have t2 : (n0 * F0 + n1 * F1 : ℚ) ≤ 8 * (1 / 6 : ℚ) * (n0 * n1 : ℕ) + (n0 + n1 : ℕ) * ((1 / 6 : ℚ) * (18 + 2 * nj +
        2 * ns + 10 * lam) + 86 / 3 - 45) := by rw [e1, e2]; push_cast at c0' c1'; linarith
    have t2' : (n0 * F0 + n1 * F1 : ℚ) ≤ (n0 + n1 : ℕ) * ((1 / 6 : ℚ) * (2 * (n0 + n1 : ℕ) + 18 + 2 * nj +
        2 * ns + 10 * lam) + 86 / 3 - 45) := by linarith
    have k1 : FJ ≤ (1 / 6 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 3 - 2 := by push_cast at a1; linarith
    have k1' : FJ ≤ (1 / 6 : ℚ) * (12 * (n0 + n1 : ℕ) + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 3 - 45 := by
      rw [e1]; push_cast at a1'; linarith
    have k2 : FS ≤ -45 / 2 := by push_cast at a2; linarith
    have k2' : FS ≤ (1 / 6 : ℚ) * (4 * (n0 + n1 : ℕ) + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 3 - 45 := by
      rw [e1]; push_cast at a2'; linarith
    have k4 : FC ≤ 2 * (1 / 6 : ℚ) * (12 + 2 * ns) + 90 / 3 - (n0 + n1 : ℕ) / 2 - nj := by
      rw [e1]; push_cast at a4; linarith
    have k4' : FC ≤ (1 / 6 : ℚ) * (16 * (n0 + n1 : ℕ) + 24 * nj + 8 * ns) + 180 / 3 - 45 := by
      rw [e1]; push_cast at a4'; linarith
    have key : 90 + (n0 * F0 + n1 * F1) + nj * FJ + ns * FS + lam * FC ≤
        lam * 18 + nj * 15 + (if 45 < 2 * (n0 + n1) then 22 else 0) + 80 := by
      have hB : (0 : ℚ) ≤ if 45 < 2 * (n0 + n1) then 22 else 0 := by split_ifs <;> norm_num
      rcases (by omega : 5 ≤ ns ∨ ns ≤ 4) with h5 | h5
      · have := many3 (by omega) hl h5 t1 t2' t3 k1 k1' k2 k2' k4 k4'
        linarith
      rcases (by omega : n0 + n1 ≤ 3 ∨ 4 ≤ n0 + n1) with h3 | h3
      · have := few3 (by omega) hl (by omega) h3 h5 hq t2 t1 t2' t3 k1 k1' k2 k2' k4 k4'
        linarith
      · exact pairs3 (by omega) hl h3 h5 t1 t2' t3 k1 k1' k2 k2' k4 k4'
    refine (le_of_eq (by norm_num)).trans (key.trans (le_of_eq ?_))
    simp [cC, cT', cP, cB, bt]

end ReflCells45
