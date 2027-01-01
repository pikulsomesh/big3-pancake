import ReflCells45.Sys

/-! The arithmetic for a part with three or more bags, for `L = 4` and `m = 45`. -/

namespace ReflCells45

set_option linter.unusedVariables false

/-- the allowed loss for the bag `C` -/
def cC (_m _L : ℕ) : ℚ := 18
/-- the allowed loss for a bag with a point in both bands -/
def cT' (_m _L : ℕ) : ℚ := 15
/-- the allowed loss for a pair -/
def cP (_m _L : ℕ) : ℚ := 0
/-- the allowed loss for a part with many pairs -/
def cB (_m _L : ℕ) : ℚ := 22
/-- the loss that is added for the weight 1/3 -/
def bt (_m W : ℕ) : ℚ := if W = 3 then 80 else 0

set_option maxHeartbeats 4000000 in
/-- Few bags, `W = 12`. -/
lemma few12 {p nj ns lam : ℕ} {T FJ FS FC : ℚ} (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : p ≤ 3) (h5 : ns ≤ 4) {q : ℕ} (hq : 4 * q ≤ p * p)
    (t2q : T ≤ 8 * (5/12 : ℚ) * q + p * ((5/12 : ℚ) * (18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 12 - 45))
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((5/12 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 12 - 45))
    (t3 : T ≤ p * ((5/12 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + 86 / 12 - 45))
    (a1 : FJ ≤ (5/12 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 12 - 2)
    (a1' : FJ ≤ (5/12 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 12 - 45)
    (a2 : FS ≤ -45 / 2)
    (a2' : FS ≤ (5/12 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 12 - 45)
    (a4 : FC ≤ 2 * (5/12 : ℚ) * (12 + 2 * ns) + 90 / 12 - p / 2 - nj)
    (a4' : FC ≤ (5/12 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 180 / 12 - 45) :
    90 + T + nj * FJ + ns * FS + lam * FC ≤ lam * 18 + nj * 15 := by
  have hq2 : q ≤ 2 := by
    have := Nat.mul_le_mul h3 h3
    omega
  clear t2
  interval_cases lam <;> interval_cases nj <;> interval_cases p <;> interval_cases ns <;>
    first | omega | (interval_cases q <;> first | omega | (push_cast at *; linarith))

set_option maxHeartbeats 4000000 in
/-- Many single points, `W = 12`. -/
lemma many12 {p nj ns lam : ℕ} {T FJ FS FC : ℚ} (hj : nj ≤ 2) (hl : lam ≤ 1)
    (h5 : 5 ≤ ns)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((5/12 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 12 - 45))
    (t3 : T ≤ p * ((5/12 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + 86 / 12 - 45))
    (a1 : FJ ≤ (5/12 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 12 - 2)
    (a1' : FJ ≤ (5/12 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 12 - 45)
    (a2 : FS ≤ -45 / 2)
    (a2' : FS ≤ (5/12 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 12 - 45)
    (a4 : FC ≤ 2 * (5/12 : ℚ) * (12 + 2 * ns) + 90 / 12 - p / 2 - nj)
    (a4' : FC ≤ (5/12 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 180 / 12 - 45) :
    90 + T + nj * FJ + ns * FS + lam * FC ≤ lam * 18 + nj * 15 := by
  have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
  have p0 : (0 : ℚ) ≤ p := by positivity
  have d2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℚ) ≤ ns by positivity)
  clear t2 t3 a1' a2' a4'
  interval_cases lam <;> interval_cases nj <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Many pairs, `W = 12`. -/
lemma pairs12 {p nj ns lam : ℕ} {T FJ FS FC : ℚ} (hj : nj ≤ 2) (hl : lam ≤ 1)
    (h3 : 4 ≤ p) (h5 : ns ≤ 4)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((5/12 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 12 - 45))
    (t3 : T ≤ p * ((5/12 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + 86 / 12 - 45))
    (a1 : FJ ≤ (5/12 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 12 - 2)
    (a1' : FJ ≤ (5/12 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 12 - 45)
    (a2 : FS ≤ -45 / 2)
    (a2' : FS ≤ (5/12 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 12 - 45)
    (a4 : FC ≤ 2 * (5/12 : ℚ) * (12 + 2 * ns) + 90 / 12 - p / 2 - nj)
    (a4' : FC ≤ (5/12 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 180 / 12 - 45) :
    90 + T + nj * FJ + ns * FS + lam * FC ≤ lam * 18 + nj * 15 + (if 45 < 2 * p then 22 else 0) := by
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast h3
  clear t3 a1' a2' a4'
  by_cases h7 : 45 < 2 * p
  · rw [if_pos h7]
    by_cases h8 : 34 ≤ p
    · have h8' : (34 : ℚ) ≤ p := by exact_mod_cast h8
      clear t2
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
    · have h9 : 23 ≤ p := by omega
      have h10 : p ≤ 33 := by omega
      clear h3' h3 h7 h8
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> interval_cases p <;> norm_num at * <;> linarith
  · rw [if_neg h7]
    have h7' : (p : ℚ) ≤ 22 := by exact_mod_cast (by omega : p ≤ 22)
    have d7 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h7')
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Few bags, `W = 3`. -/
lemma few3 {p nj ns lam : ℕ} {T FJ FS FC : ℚ} (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : p ≤ 3) (h5 : ns ≤ 4) {q : ℕ} (hq : 4 * q ≤ p * p)
    (t2q : T ≤ 8 * (1/6 : ℚ) * q + p * ((1/6 : ℚ) * (18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 3 - 45))
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((1/6 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 3 - 45))
    (t3 : T ≤ p * ((1/6 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + 86 / 3 - 45))
    (a1 : FJ ≤ (1/6 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 3 - 2)
    (a1' : FJ ≤ (1/6 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 3 - 45)
    (a2 : FS ≤ -45 / 2)
    (a2' : FS ≤ (1/6 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 3 - 45)
    (a4 : FC ≤ 2 * (1/6 : ℚ) * (12 + 2 * ns) + 90 / 3 - p / 2 - nj)
    (a4' : FC ≤ (1/6 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 180 / 3 - 45) :
    90 + T + nj * FJ + ns * FS + lam * FC ≤ lam * 18 + nj * 15 + 80 := by
  have hq2 : q ≤ 2 := by
    have := Nat.mul_le_mul h3 h3
    omega
  clear t2
  interval_cases lam <;> interval_cases nj <;> interval_cases p <;> interval_cases ns <;>
    first | omega | (interval_cases q <;> first | omega | (push_cast at *; linarith))

set_option maxHeartbeats 4000000 in
/-- Many single points, `W = 3`. -/
lemma many3 {p nj ns lam : ℕ} {T FJ FS FC : ℚ} (hj : nj ≤ 2) (hl : lam ≤ 1)
    (h5 : 5 ≤ ns)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((1/6 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 3 - 45))
    (t3 : T ≤ p * ((1/6 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + 86 / 3 - 45))
    (a1 : FJ ≤ (1/6 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 3 - 2)
    (a1' : FJ ≤ (1/6 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 3 - 45)
    (a2 : FS ≤ -45 / 2)
    (a2' : FS ≤ (1/6 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 3 - 45)
    (a4 : FC ≤ 2 * (1/6 : ℚ) * (12 + 2 * ns) + 90 / 3 - p / 2 - nj)
    (a4' : FC ≤ (1/6 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 180 / 3 - 45) :
    90 + T + nj * FJ + ns * FS + lam * FC ≤ lam * 18 + nj * 15 + 80 := by
  have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
  have p0 : (0 : ℚ) ≤ p := by positivity
  have d2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℚ) ≤ ns by positivity)
  clear t2 t3 a1' a2' a4'
  interval_cases lam <;> interval_cases nj <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Many pairs, `W = 3`. -/
lemma pairs3 {p nj ns lam : ℕ} {T FJ FS FC : ℚ} (hj : nj ≤ 2) (hl : lam ≤ 1)
    (h3 : 4 ≤ p) (h5 : ns ≤ 4)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((1/6 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + 86 / 3 - 45))
    (t3 : T ≤ p * ((1/6 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + 86 / 3 - 45))
    (a1 : FJ ≤ (1/6 : ℚ) * (8 + 2 * ns + 8 * lam) + 45 / 3 - 2)
    (a1' : FJ ≤ (1/6 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 135 / 3 - 45)
    (a2 : FS ≤ -45 / 2)
    (a2' : FS ≤ (1/6 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + 45 / 3 - 45)
    (a4 : FC ≤ 2 * (1/6 : ℚ) * (12 + 2 * ns) + 90 / 3 - p / 2 - nj)
    (a4' : FC ≤ (1/6 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 180 / 3 - 45) :
    90 + T + nj * FJ + ns * FS + lam * FC ≤ lam * 18 + nj * 15 + (if 45 < 2 * p then 22 else 0) + 80 := by
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast h3
  clear t3 a1' a2' a4'
  by_cases h7 : 45 < 2 * p
  · rw [if_pos h7]
    by_cases h8 : 34 ≤ p
    · have h8' : (34 : ℚ) ≤ p := by exact_mod_cast h8
      clear t2
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
    · have h9 : 23 ≤ p := by omega
      have h10 : p ≤ 33 := by omega
      clear h3' h3 h7 h8
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> interval_cases p <;> norm_num at * <;> linarith
  · rw [if_neg h7]
    have h7' : (p : ℚ) ≤ 22 := by exact_mod_cast (by omega : p ≤ 22)
    have d7 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h7')
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith

end ReflCells45
