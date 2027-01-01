import ReflCells45.Blocks

/-! The arithmetic for blocks whose single bags have few points, for `L = 4` and `m = 45`. Here `s`, `p`, `j`, `c` are the
numbers of bags with one point, of pairs, of bags with a point in both bands, and of the bag `C`. -/

namespace ReflCells45

set_option maxHeartbeats 4000000 in
/-- At most one other part. -/
lemma small {s p j c a : ℕ} (hc : c ≤ 1) (hj : j ≤ 2) (ha : a ≤ s + 2 * p + 3 * j + 4 * c) (hk : a ≤ 18) {F : ℚ}
    (h : s * (45 - 2 * ((a : ℚ) - 1)) + p * (45 - 45 / 86 * (2 * a + 4)) + j * (45 - 45 / 123 * (4 * a - 4)) ≤ F) :
    (2 ≤ s + p + j + c → 8 ≤ F) ∧ (3 ≤ s + p + j + c → 53 ≤ F) := by
  have hk' : (a : ℚ) ≤ 18 := by exact_mod_cast hk
  have ha' : (a : ℚ) ≤ s + 2 * p + 3 * j + 4 * c := by exact_mod_cast ha
  have s0 : (0 : ℚ) ≤ s := by positivity
  have p0 : (0 : ℚ) ≤ p := by positivity
  have j0 : (0 : ℚ) ≤ j := by positivity
  have z1 := mul_le_mul_of_nonneg_left (show (11 : ℚ) ≤ 45 - 2 * ((a : ℚ) - 1) by linarith) s0
  have z2 := mul_le_mul_of_nonneg_left (show (24 : ℚ) ≤ 45 - 45 / 86 * (2 * a + 4) by linarith) p0
  have z3 := mul_le_mul_of_nonneg_left (show (20 : ℚ) ≤ 45 - 45 / 123 * (4 * a - 4) by linarith) j0
  constructor
  · intro h2
    have : (1 : ℚ) ≤ s + p + j := by exact_mod_cast (by omega : 1 ≤ s + p + j)
    linarith
  · intro h3
    by_cases hs : 5 ≤ s
    · have : (5 : ℚ) ≤ s := by exact_mod_cast hs
      linarith
    by_cases hp : 3 ≤ p
    · have : (3 : ℚ) ≤ p := by exact_mod_cast hp
      linarith
    have hs' : s ≤ 4 := by omega
    have hp' : p ≤ 2 := by omega
    clear hs hp
    generalize (a : ℚ) = x at *
    interval_cases c <;> interval_cases j <;> interval_cases p <;> interval_cases s <;>
      first | omega | (norm_num at *; linarith)

set_option maxHeartbeats 8000000 in
/-- Two other parts, one of them with `e` points. -/
lemma small' {s p j c a e : ℕ} (hc : c ≤ 1) (hj : j ≤ 2) (ha : a ≤ s + 2 * p + 3 * j + 4 * c)
    (hb : s + 2 * p + 3 * j ≤ a) (hk : a ≤ 18) (he : e + 2 * c + j ≤ 8) (hS : 2 ≤ s + p + j + c) {F : ℚ}
    (h : s * 45 - s * (2 * ((a : ℚ) + e) - s + 4) + p * (45 - 45 / 86 * (2 * ((a : ℚ) + e) + 4)) +
      j * (45 - 45 / 123 * (4 * ((a : ℚ) + e) - 4)) ≤ F) : 16 ≤ F := by
  have hk' : (a : ℚ) + e ≤ 26 - 2 * c - j := by
    have : ((a + e + 2 * c + j : ℕ) : ℚ) ≤ (26 : ℕ) := by exact_mod_cast (by omega : a + e + 2 * c + j ≤ 26)
    push_cast at this; linarith
  have ha' : (a : ℚ) + e ≤ s + 2 * p + 2 * j + 2 * c + 8 := by
    have : ((a + e : ℕ) : ℚ) ≤ (s + 2 * p + 2 * j + 2 * c + 8 : ℕ) := by exact_mod_cast (by omega)
    push_cast at this; linarith
  have hp : p ≤ 9 := by omega
  have hs : s ≤ 18 := by omega
  generalize (a : ℚ) + e = x at *
  clear he ha
  interval_cases c <;> interval_cases j <;> interval_cases p <;> interval_cases s <;>
    first | omega | (norm_num at *; linarith)

end ReflCells45
