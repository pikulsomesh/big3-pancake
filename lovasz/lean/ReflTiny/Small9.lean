import ReflTiny.Blocks

/-! The arithmetic for blocks whose single bags have few points, for `L = 4` and `51 ≤ m ≤ 58`. -/

namespace ReflTiny

set_option maxHeartbeats 4000000 in
lemma small9 {s p j c a m : ℕ} {n V1 V2 V3 : ℚ} (m1 : 51 ≤ m) (m2 : m ≤ 58) (hc : c ≤ 1) (hj : j ≤ 2)
    (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : a ≤ 18) (hn : n = a)
    (v1 : m - 2 * (n - 1) ≤ V1) (v2 : m - 51 / 98 * (2 * n + 4) ≤ V2) (v3 : m - 51 / 141 * (4 * n - 4) ≤ V3) :
    (2 ≤ s + p + j + c → 8 ≤ s * V1 + p * V2 + j * V3) ∧ (3 ≤ s + p + j + c → m + 8 ≤ s * V1 + p * V2 + j * V3) ∧
    (4 ≤ s + p + j + c → 2 * m ≤ s * V1 + p * V2 + j * V3) := by
  rw [hn] at *
  have m1' : (51 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 58 := by exact_mod_cast m2
  have hk' : (a : ℚ) ≤ 18 := by exact_mod_cast hk
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have s0 : (0 : ℚ) ≤ s := by positivity
  have a0 : (0 : ℚ) ≤ a := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have w1 : (17 : ℚ) ≤ V1 := by linarith
  have w2 : (m / 2 : ℚ) ≤ V2 := by linarith
  have w3 : (0 : ℚ) ≤ V3 := by linarith
  have z1 := mul_le_mul_of_nonneg_left w1 s0
  have z2 := mul_le_mul_of_nonneg_left w2 p0
  have z3 := mul_le_mul_of_nonneg_left w3 j0
  clear hn
  generalize (a : ℚ) = A at *
  by_cases hq : 4 ≤ p
  · have hq' : (4 : ℚ) ≤ p := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right hq' (show (0 : ℚ) ≤ m / 2 by linarith)
    have h2 : (2 * m : ℚ) ≤ s * V1 + p * V2 + j * V3 := by linarith
    exact ⟨fun _ => by linarith, fun _ => by linarith, fun _ => h2⟩
  have hp3 : p ≤ 3 := by omega
  have hj3 : j ≤ 6 := by omega
  by_cases hs : s ≤ 8
  · clear z1 z2 z3
    interval_cases c <;> interval_cases p <;> interval_cases j <;> first | omega | (
      clear hq hk ha s0 p0 j0
      interval_cases s <;> norm_num at ha' ⊢ <;> (try constructorm* _ ∧ _) <;> linarith)
  have hs' : (9 : ℚ) ≤ s := by exact_mod_cast (by omega : 9 ≤ s)
  have h2 : (2 * m : ℚ) ≤ s * V1 + p * V2 + j * V3 := by
    have y2 : (0 : ℚ) ≤ p * (m / 2) := by positivity
    linarith
  exact ⟨fun _ => by linarith, fun _ => by linarith, fun _ => h2⟩


set_option maxHeartbeats 4000000 in
/-- If there are two other parts, and one of them has `e` points. -/
lemma small9' {s p j c a e m : ℕ} {n V1 V2 V3 : ℚ} (m1 : 51 ≤ m) (m2 : m ≤ 58) (hc : c ≤ 1) (hj : j ≤ 2)
    (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : a ≤ 18) (he : e ≤ 7) (hn : n ≤ a + e)
    (v1 : m - 2 * (n - 1) ≤ V1) (v2 : m - 51 / 98 * (2 * n + 4) ≤ V2) (v3 : m - 51 / 141 * (4 * n - 4) ≤ V3) (hS : 2 ≤ s + p + j + c) : 16 ≤ s * V1 + p * V2 + j * V3 := by
  have m1' : (51 : ℚ) ≤ m := by exact_mod_cast m1
  have hk' : (a : ℚ) ≤ 18 := by exact_mod_cast hk
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have he' : (e : ℚ) ≤ 7 := by exact_mod_cast he
  have s0 : (0 : ℚ) ≤ s := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have w1 : (3 : ℚ) ≤ V1 := by linarith
  have w2 : (16 : ℚ) ≤ V2 := by linarith
  have w3 : (16 : ℚ) ≤ V3 := by linarith
  have z1 := mul_le_mul_of_nonneg_left w1 s0
  have z2 := mul_le_mul_of_nonneg_left w2 p0
  have z3 := mul_le_mul_of_nonneg_left w3 j0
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


end ReflTiny
