import ReflTiny.Sys

/-! The arithmetic for a part with three or more bags. -/

namespace ReflTiny

/-- the allowed loss for the bag `C` -/
def cC (m L : ℕ) : ℚ := if L = 2 then 30 else if L = 4 then (if m ≤ 58 then 32 else m / 4 + 20) else 26
/-- the allowed loss for a bag with a point in both bands -/
def cT' (m L : ℕ) : ℚ := if L = 8 then m / 12 + 10 else if L = 4 ∧ m ≤ 58 then 13 else 15
/-- the allowed loss for a pair -/
def cP (m L : ℕ) : ℚ := if L = 2 then 1 / 2 else if L = 4 then (if m ≤ 58 then 1 / 8 else 3 / 4) else 0
/-- the allowed loss for a part with more than half of the pairs -/
def cB (m L : ℕ) : ℚ := if L = 8 then 50 else if L = 4 ∧ m ≤ 58 then 22 else 0

set_option maxHeartbeats 4000000 in
/-- Few bags, `L = 2`. -/
lemma few2 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 41 ≤ m) (m2 : m ≤ 100) (hj : nj ≤ 0) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : p ≤ 3) (h5 : ns ≤ 4) {q : ℕ} (hq : 4 * q ≤ p * p)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ 8 * (3/8 : ℚ) * q + p * ((3/8 : ℚ) * (6 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 8 - m))
    (t3 : T ≤ p * ((3/8 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 8 - m))
    (a1 : FJ ≤ (3/8 : ℚ) * (0 + 2 * ns + 8 * lam) + m / 8 - 2)
    (a1' : FJ ≤ (3/8 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (3/8 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m)
    (a4 : FC ≤ 2 * (3/8 : ℚ) * (4 + 2 * ns) + 2 * m / 8 - p / 2 - nj)
    (a4' : FC ≤ (3/8 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 8 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 30 + nj * 15 + p * (1 / 2) := by
  have m1' : (41 : ℚ) ≤ m := by exact_mod_cast m1
  have hq2 : q ≤ 2 := by
    have := Nat.mul_le_mul h3 h3
    omega
  interval_cases lam <;> interval_cases nj <;> interval_cases p <;> interval_cases ns <;>
    first | omega | (interval_cases q <;> first | omega | (push_cast at *; linarith))

set_option maxHeartbeats 4000000 in
/-- Many single points, `L = 2`. -/
lemma many2 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 41 ≤ m) (m2 : m ≤ 100) (hj : nj ≤ 0) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h5 : 5 ≤ ns)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((3/8 : ℚ) * (2 * p + 6 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 8 - m))
    (t3 : T ≤ p * ((3/8 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 8 - m))
    (a1 : FJ ≤ (3/8 : ℚ) * (0 + 2 * ns + 8 * lam) + m / 8 - 2)
    (a1' : FJ ≤ (3/8 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (3/8 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m)
    (a4 : FC ≤ 2 * (3/8 : ℚ) * (4 + 2 * ns) + 2 * m / 8 - p / 2 - nj)
    (a4' : FC ≤ (3/8 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 8 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 30 + nj * 15 + p * (1 / 2) := by
  have m1' : (41 : ℚ) ≤ m := by exact_mod_cast m1
  have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
  have p0 : (0 : ℚ) ≤ p := by positivity
  have d2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℚ) ≤ ns by positivity)
  have d6 : (0 : ℚ) ≤ (ns - 5) * (m - 41) := mul_nonneg (by linarith) (by linarith)
  clear t2 t3 a1' a2' a4'
  interval_cases lam <;> interval_cases nj <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Many pairs, `L = 2`. -/
lemma pairs2 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 41 ≤ m) (m2 : m ≤ 100) (hj : nj ≤ 0) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : 4 ≤ p) (h5 : ns ≤ 4)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((3/8 : ℚ) * (2 * p + 6 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 8 - m))
    (t3 : T ≤ p * ((3/8 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 8 - m))
    (a1 : FJ ≤ (3/8 : ℚ) * (0 + 2 * ns + 8 * lam) + m / 8 - 2)
    (a1' : FJ ≤ (3/8 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (3/8 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m)
    (a4 : FC ≤ 2 * (3/8 : ℚ) * (4 + 2 * ns) + 2 * m / 8 - p / 2 - nj)
    (a4' : FC ≤ (3/8 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 8 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 30 + nj * 15 + p * (1 / 2) := by
  have m1' : (41 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 100 := by exact_mod_cast m2
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast h3
  have d8 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 m1')
  clear t3 a1' a2' a4'
  by_cases h6 : p + 6 + nj + ns + 5 * lam ≤ m + 1
  · have h6' : (p + 6 + nj + ns + 5 * lam : ℚ) ≤ m + 1 := by exact_mod_cast h6
    have d6 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h6')
    clear h6
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
  · have h6' : (m + 2 : ℚ) ≤ p + 6 + nj + ns + 5 * lam := by exact_mod_cast (by omega : m + 2 ≤ p + 6 + nj + ns + 5 * lam)
    clear h6 t2
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Few bags, `L = 4`. -/
lemma few4 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 59 ≤ m) (m2 : m ≤ 100) (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : p ≤ 3) (h5 : ns ≤ 4) {q : ℕ} (hq : 4 * q ≤ p * p)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ 8 * (3/8 : ℚ) * q + p * ((3/8 : ℚ) * (18 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 8 - m))
    (t3 : T ≤ p * ((3/8 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 8 - m))
    (a1 : FJ ≤ (3/8 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 8 - 2)
    (a1' : FJ ≤ (3/8 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (3/8 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m)
    (a4 : FC ≤ 2 * (3/8 : ℚ) * (12 + 2 * ns) + 2 * m / 8 - p / 2 - nj)
    (a4' : FC ≤ (3/8 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 8 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * (m / 4 + 20) + nj * 15 + p * (3 / 4) := by
  have m1' : (59 : ℚ) ≤ m := by exact_mod_cast m1
  have hq2 : q ≤ 2 := by
    have := Nat.mul_le_mul h3 h3
    omega
  interval_cases lam <;> interval_cases nj <;> interval_cases p <;> interval_cases ns <;>
    first | omega | (interval_cases q <;> first | omega | (push_cast at *; linarith))

set_option maxHeartbeats 4000000 in
/-- Many single points, `L = 4`. -/
lemma many4 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 59 ≤ m) (m2 : m ≤ 100) (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h5 : 5 ≤ ns)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((3/8 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 8 - m))
    (t3 : T ≤ p * ((3/8 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 8 - m))
    (a1 : FJ ≤ (3/8 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 8 - 2)
    (a1' : FJ ≤ (3/8 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (3/8 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m)
    (a4 : FC ≤ 2 * (3/8 : ℚ) * (12 + 2 * ns) + 2 * m / 8 - p / 2 - nj)
    (a4' : FC ≤ (3/8 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 8 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * (m / 4 + 20) + nj * 15 + p * (3 / 4) := by
  have m1' : (59 : ℚ) ≤ m := by exact_mod_cast m1
  have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
  have p0 : (0 : ℚ) ≤ p := by positivity
  have d2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℚ) ≤ ns by positivity)
  have d6 : (0 : ℚ) ≤ (ns - 5) * (m - 59) := mul_nonneg (by linarith) (by linarith)
  clear t2 t3 a1' a2' a4'
  interval_cases lam <;> interval_cases nj <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Many pairs, `L = 4`. -/
lemma pairs4 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 59 ≤ m) (m2 : m ≤ 100) (hj : nj ≤ 2) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : 4 ≤ p) (h5 : ns ≤ 4)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((3/8 : ℚ) * (2 * p + 18 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 8 - m))
    (t3 : T ≤ p * ((3/8 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 8 - m))
    (a1 : FJ ≤ (3/8 : ℚ) * (8 + 2 * ns + 8 * lam) + m / 8 - 2)
    (a1' : FJ ≤ (3/8 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 8 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (3/8 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 8 - m)
    (a4 : FC ≤ 2 * (3/8 : ℚ) * (12 + 2 * ns) + 2 * m / 8 - p / 2 - nj)
    (a4' : FC ≤ (3/8 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 8 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * (m / 4 + 20) + nj * 15 + p * (3 / 4) := by
  have m1' : (59 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 100 := by exact_mod_cast m2
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast h3
  have d8 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 m1')
  clear t3 a1' a2' a4'
  by_cases h6 : p + 12 + nj + ns + 5 * lam ≤ m + 1
  · have h6' : (p + 12 + nj + ns + 5 * lam : ℚ) ≤ m + 1 := by exact_mod_cast h6
    have d6 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h6')
    clear h6
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
  · have h6' : (m + 2 : ℚ) ≤ p + 12 + nj + ns + 5 * lam := by exact_mod_cast (by omega : m + 2 ≤ p + 12 + nj + ns + 5 * lam)
    clear h6 t2
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Few bags, `L = 8`. -/
lemma few8 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 105 ≤ m) (m2 : m ≤ 170) (hj : nj ≤ 6) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : p ≤ 3) (h5 : ns ≤ 4) {q : ℕ} (hq : 4 * q ≤ p * p)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ 8 * (5/12 : ℚ) * q + p * ((5/12 : ℚ) * (42 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 12 - m))
    (t3 : T ≤ p * ((5/12 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 12 - m))
    (a1 : FJ ≤ (5/12 : ℚ) * (24 + 2 * ns + 8 * lam) + m / 12 - 2)
    (a1' : FJ ≤ (5/12 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 12 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (5/12 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 12 - m)
    (a4 : FC ≤ 2 * (5/12 : ℚ) * (28 + 2 * ns) + 2 * m / 12 - p / 2 - nj)
    (a4' : FC ≤ (5/12 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 12 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 26 + nj * (m / 12 + 10) + p * (0) := by
  have m1' : (105 : ℚ) ≤ m := by exact_mod_cast m1
  have hq2 : q ≤ 2 := by
    have := Nat.mul_le_mul h3 h3
    omega
  interval_cases lam <;> interval_cases nj <;> interval_cases p <;> interval_cases ns <;>
    first | omega | (interval_cases q <;> first | omega | (push_cast at *; linarith))

set_option maxHeartbeats 4000000 in
/-- Many single points, `L = 8`. -/
lemma many8 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 105 ≤ m) (m2 : m ≤ 170) (hj : nj ≤ 6) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h5 : 5 ≤ ns)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((5/12 : ℚ) * (2 * p + 42 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 12 - m))
    (t3 : T ≤ p * ((5/12 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 12 - m))
    (a1 : FJ ≤ (5/12 : ℚ) * (24 + 2 * ns + 8 * lam) + m / 12 - 2)
    (a1' : FJ ≤ (5/12 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 12 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (5/12 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 12 - m)
    (a4 : FC ≤ 2 * (5/12 : ℚ) * (28 + 2 * ns) + 2 * m / 12 - p / 2 - nj)
    (a4' : FC ≤ (5/12 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 12 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 26 + nj * (m / 12 + 10) + p * (0) := by
  have m1' : (105 : ℚ) ≤ m := by exact_mod_cast m1
  have h5' : (5 : ℚ) ≤ ns := by exact_mod_cast h5
  have p0 : (0 : ℚ) ≤ p := by positivity
  have d2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℚ) ≤ ns by positivity)
  have d6 : (0 : ℚ) ≤ (ns - 5) * (m - 105) := mul_nonneg (by linarith) (by linarith)
  clear t2 t3 a1' a2' a4'
  interval_cases lam <;> interval_cases nj <;> push_cast at * <;> linarith

set_option maxHeartbeats 4000000 in
/-- Many pairs, `L = 8`. -/
lemma pairs8 {p nj ns lam m : ℕ} {T FJ FS FC : ℚ} (m1 : 105 ≤ m) (m2 : m ≤ 170) (hj : nj ≤ 6) (hl : lam ≤ 1) (hz : 3 ≤ p + nj + ns + lam)
    (h3 : 4 ≤ p) (h5 : ns ≤ 4)
    (t1 : T ≤ -2 * p)
    (t2 : T ≤ p * ((5/12 : ℚ) * (2 * p + 42 + 2 * nj + 2 * ns + 10 * lam) + (2 * m - 4) / 12 - m))
    (t3 : T ≤ p * ((5/12 : ℚ) * (8 * p + 12 * nj + 4 * ns + 16 * lam - 8) + (2 * m - 4) / 12 - m))
    (a1 : FJ ≤ (5/12 : ℚ) * (24 + 2 * ns + 8 * lam) + m / 12 - 2)
    (a1' : FJ ≤ (5/12 : ℚ) * (12 * p + 18 * nj + 6 * ns + 24 * lam - 18) + 3 * m / 12 - m)
    (a2 : FS ≤ -m / 2)
    (a2' : FS ≤ (5/12 : ℚ) * (4 * p + 6 * nj + 2 * ns + 8 * lam - 2) + m / 12 - m)
    (a4 : FC ≤ 2 * (5/12 : ℚ) * (28 + 2 * ns) + 2 * m / 12 - p / 2 - nj)
    (a4' : FC ≤ (5/12 : ℚ) * (16 * p + 24 * nj + 8 * ns) + 4 * m / 12 - m) :
    2 * m + T + nj * FJ + ns * FS + lam * FC ≤ lam * 26 + nj * (m / 12 + 10) + p * (0) + if m < 2 * p then 50 else 0 := by
  have m1' : (105 : ℚ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℚ) ≤ 170 := by exact_mod_cast m2
  have h3' : (4 : ℚ) ≤ p := by exact_mod_cast h3
  have d8 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 m1')
  clear t3 a1' a2' a4'
  by_cases h6 : p + 24 + nj + ns + 5 * lam ≤ m + 1
  · have h6' : (p + 24 + nj + ns + 5 * lam : ℚ) ≤ m + 1 := by exact_mod_cast h6
    have d6 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h6')
    have hB : (0 : ℚ) ≤ if m < 2 * p then 50 else 0 := by split_ifs <;> norm_num
    by_cases h7 : m < 2 * p
    · rw [if_pos h7]
      have h7' : (m : ℚ) < 2 * p := by exact_mod_cast h7
      clear hB h7 h6
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
    · rw [if_neg h7]
      have h7' : (2 * p : ℚ) ≤ m := by exact_mod_cast not_lt.1 h7
      have d7 := mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h7')
      clear hB h7 h6
      interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith
  · have h6' : (m + 2 : ℚ) ≤ p + 24 + nj + ns + 5 * lam := by exact_mod_cast (by omega : m + 2 ≤ p + 24 + nj + ns + 5 * lam)
    rw [if_pos (by omega)]
    clear h6 t2
    interval_cases lam <;> interval_cases nj <;> interval_cases ns <;> push_cast at * <;> linarith

end ReflTiny
