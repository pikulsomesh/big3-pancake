import ReflTiny.Blocks

/-! The arithmetic for blocks whose single bags have few points. Here `s`, `p`, `j`, `c` are the numbers of single
points, pairs, bags with a point in both bands, and bags `C`, and `a` is the number of their points. -/

namespace ReflTiny

set_option maxHeartbeats 4000000 in
lemma small8 {s p j c a m : ℕ} {n V1 V2 V3 : ℚ} (m1 : 105 ≤ m) (m2 : m ≤ 170) (hc : c ≤ 1) (hj : j ≤ 6)
    (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : 2 * a + 2 ≤ m - 46) (hn : n = a)
    (v1 : m - 2 * (n - 1) ≤ V1) (v2 : m - 105 / 206 * (2 * n + 12) ≤ V2) (v3 : m - 35 / 101 * (6 * n - 18) ≤ V3) :
    (2 ≤ s + p + j + c → 8 ≤ s * V1 + p * V2 + j * V3) ∧ (3 ≤ s + p + j + c → m + 8 ≤ s * V1 + p * V2 + j * V3) ∧
    (4 ≤ s + p + j + c → 2 * m ≤ s * V1 + p * V2 + j * V3) := by
  rw [hn] at *
  have m1' : (105 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 170 := by exact_mod_cast m2
  have hk' : (2 * a + 2 + 46 : ℚ) ≤ m := by exact_mod_cast (by omega : 2 * a + 2 + 46 ≤ m)
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have s0 : (0 : ℚ) ≤ s := by positivity
  have a0 : (0 : ℚ) ≤ a := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have w1 : (50 : ℚ) ≤ V1 := by linarith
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


end ReflTiny
