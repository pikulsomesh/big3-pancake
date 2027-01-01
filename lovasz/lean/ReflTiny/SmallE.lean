import ReflTiny.Blocks

/-! The arithmetic for blocks whose single bags have few points. Here `s`, `p`, `j`, `c` are the numbers of single
points, pairs, bags with a point in both bands, and bags `C`, and `a` is the number of their points. -/

namespace ReflTiny

set_option maxHeartbeats 4000000 in
/-- If there are two other parts, and one of them has `e` points. -/
lemma small2' {s p j c a e m : ℕ} {n V1 V2 V3 : ℚ} (m1 : 41 ≤ m) (m2 : m ≤ 100) (hc : c ≤ 1) (hj : j ≤ 0)
    (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : 2 * a + 2 ≤ m - 11) (he : e ≤ 6) (hn : n ≤ a + e)
    (v1 : m - 2 * (n - 1) ≤ V1) (v2 : m - 41 / 78 * (2 * n) ≤ V2) (v3 : m - 5 / 2 * n ≤ V3) (hS : 2 ≤ s + p + j + c) : 16 ≤ s * V1 + p * V2 + j * V3 := by
  have m1' : (41 : ℚ) ≤ m := by exact_mod_cast m1
  have hk' : (2 * a + 2 + 11 : ℚ) ≤ m := by exact_mod_cast (by omega : 2 * a + 2 + 11 ≤ m)
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have he' : (e : ℚ) ≤ 6 := by exact_mod_cast he
  have s0 : (0 : ℚ) ≤ s := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have w1 : (3 : ℚ) ≤ V1 := by linarith
  have w2 : (16 : ℚ) ≤ V2 := by linarith
  have w3 : (j : ℚ) = 0 := by exact_mod_cast (by omega : j = 0)
  have z1 := mul_le_mul_of_nonneg_left w1 s0
  have z2 := mul_le_mul_of_nonneg_left w2 p0
  have z3 : (j : ℚ) * 16 ≤ j * V3 := by rw [w3]; simp
  by_cases hq : 1 ≤ p + j
  · have hq' : (1 : ℚ) ≤ p + j := by exact_mod_cast hq
    linarith
  obtain rfl : p = 0 := by omega
  obtain rfl : j = 0 := by omega
  by_cases hs : s ≤ 5
  · clear z1 z2 z3
    interval_cases c <;> interval_cases s <;> first | omega | (push_cast at *; linarith)
  · have hs' : (6 : ℚ) ≤ s := by exact_mod_cast (by omega : 6 ≤ s)
    push_cast at *; linarith

set_option maxHeartbeats 4000000 in
/-- If there are two other parts, and one of them has `e` points. -/
lemma small4' {s p j c a e m : ℕ} {n V1 V2 V3 : ℚ} (m1 : 59 ≤ m) (m2 : m ≤ 100) (hc : c ≤ 1) (hj : j ≤ 2)
    (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : 2 * a + 2 ≤ m - 25) (he : e ≤ 7) (hn : n ≤ a + e)
    (v1 : m - 2 * (n - 1) ≤ V1) (v2 : m - 59 / 114 * (2 * n + 4) ≤ V2) (v3 : m - 59 / 165 * (6 * n - 18) ≤ V3) (hS : 2 ≤ s + p + j + c) : 16 ≤ s * V1 + p * V2 + j * V3 := by
  have m1' : (59 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 100 := by exact_mod_cast m2
  have hk' : (2 * a + 2 + 25 : ℚ) ≤ m := by exact_mod_cast (by omega : 2 * a + 2 + 25 ≤ m)
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have he' : (e : ℚ) ≤ 7 := by exact_mod_cast he
  have s0 : (0 : ℚ) ≤ s := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have w1 : (15 : ℚ) ≤ V1 := by linarith
  have w2 : (16 : ℚ) ≤ V2 := by linarith
  have w3 : (13 : ℚ) ≤ V3 := by linarith
  have z1 := mul_le_mul_of_nonneg_left w1 s0
  have z2 := mul_le_mul_of_nonneg_left w2 p0
  have z3 := mul_le_mul_of_nonneg_left w3 j0
  by_cases hq : 2 ≤ s + p + j
  · have hq' : (2 : ℚ) ≤ s + p + j := by exact_mod_cast hq
    linarith
  rcases (by omega : (s = 1 ∧ p = 0 ∧ j = 0) ∨ (s = 0 ∧ p = 1 ∧ j = 0) ∨ (s = 0 ∧ p = 0 ∧ j = 1)) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  obtain rfl : c = 1 := by omega
  all_goals push_cast at *; linarith

set_option maxHeartbeats 4000000 in
/-- If there are two other parts, and one of them has `e` points. -/
lemma small8' {s p j c a e m : ℕ} {n V1 V2 V3 : ℚ} (m1 : 105 ≤ m) (m2 : m ≤ 170) (hc : c ≤ 1) (hj : j ≤ 6)
    (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : 2 * a + 2 ≤ m - 46) (he : e ≤ 7) (hn : n ≤ a + e)
    (v1 : m - 2 * (n - 1) ≤ V1) (v2 : m - 105 / 206 * (2 * n + 12) ≤ V2) (v3 : m - 35 / 101 * (6 * n - 18) ≤ V3) (hS : 2 ≤ s + p + j + c) : 16 ≤ s * V1 + p * V2 + j * V3 := by
  have m1' : (105 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 170 := by exact_mod_cast m2
  have hk' : (2 * a + 2 + 46 : ℚ) ≤ m := by exact_mod_cast (by omega : 2 * a + 2 + 46 ≤ m)
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have he' : (e : ℚ) ≤ 7 := by exact_mod_cast he
  have s0 : (0 : ℚ) ≤ s := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have w1 : (15 : ℚ) ≤ V1 := by linarith
  have w2 : (16 : ℚ) ≤ V2 := by linarith
  have w3 : (13 : ℚ) ≤ V3 := by linarith
  have z1 := mul_le_mul_of_nonneg_left w1 s0
  have z2 := mul_le_mul_of_nonneg_left w2 p0
  have z3 := mul_le_mul_of_nonneg_left w3 j0
  by_cases hq : 2 ≤ s + p + j
  · have hq' : (2 : ℚ) ≤ s + p + j := by exact_mod_cast hq
    linarith
  rcases (by omega : (s = 1 ∧ p = 0 ∧ j = 0) ∨ (s = 0 ∧ p = 1 ∧ j = 0) ∨ (s = 0 ∧ p = 0 ∧ j = 1)) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  obtain rfl : c = 1 := by omega
  all_goals push_cast at *; linarith

end ReflTiny
