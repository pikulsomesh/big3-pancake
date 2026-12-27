import SmallM.Facts

/-! The finite lists of inequalities in `SMALL_M.md` (`[P1]`, `[P2]`, `[P4]`), for `7 ≤ m ≤ 20`. -/

namespace SmallM

/-- the bound for sets of points where the small sets end -/
def Nm (m : ℕ) : ℕ := if m = 8 then 35 else 36

/-- [P1] for parts without special bag -/
lemma P1_small : ∀ m ∈ Finset.range 21, ∀ s ∈ Finset.range 40, ∀ d ∈ Finset.range 40, 7 ≤ m → 3 ≤ s + d →
    min (X (s + 2 * d)) (X s + min (5 * s) (s * d) + min (2 * d) (d * (d - 1) / 2)) + 2 + 2 * (m - 1) ≤ (s + d) * (m - 1) ∨
    (m * s + min (5 * s) (2 * (m - 1) * d)) / 2 + 2 * d + 2 + 2 * (m - 1) ≤ (s + d) * (m - 1) := by
  decide +kernel

/-- twice the value (times `m`) of the triples of a block at a set of bags -/
def V1 (m s d : ℕ) : ℕ :=
  2 * m * min (X (s + 2 * d)) (X s + min (5 * s) (s * d) + min (2 * d) (d * (d - 1) / 2)) +
    m * min (X (s + 2 * d)) (X s + min (5 * s) (s * d)) + (m - 2) * X s

/-- the same with one part of two bags -/
def V2 (m s d : ℕ) : ℕ :=
  m * min (X (s + 2 * d + 4)) (min (X (s + 2 * d)) (X s + min (5 * s) (s * d) + min (2 * d) (d * (d - 1) / 2)) + 2 * (s + d)) +
  m * min (X (s + 2 * d + 4)) (min (X (s + 2 * d)) (X s + min (5 * s) (s * d) + min (2 * d) (d * (d - 1) / 2)) + 2 * s) +
    m * min (X (s + 2 * d)) (X s + min (5 * s) (s * d)) + (m - 2) * X s

/-- `4 f(n)` is at least `y` -/
def fge (m n y : ℕ) : Prop := y + 6 * X n ≤ (4 * m - 5) * n

instance (m n y : ℕ) : Decidable (fge m n y) := inferInstanceAs (Decidable (_ ≤ _))

/-- [P2] -/
lemma P2 : ∀ m ∈ Finset.range 21, ∀ s ∈ Finset.range 37, ∀ d ∈ Finset.range 19, 7 ≤ m → s + 2 * d ≤ Nm m → ¬ fge m (s + 2 * d) (32 * (m - 1)) →
    (3 ≤ s + d → (s + d) % 2 = 1 → V1 m s d + 2 * m * m ≤ 2 * m * ((s + d) * (m - 1))) ∧
    (2 ≤ s + d → (s + d) % 2 = 0 → V1 m s d + 12 * m ≤ 2 * m * ((s + d) * (m - 1)) ∧
      V2 m s d + 2 * m ≤ 2 * m * ((s + d) * (m - 1))) ∧
    (4 ≤ s + d → (s + d) % 2 = 0 → 2 * m * X (s + 2 * d) + (m - 2) * X s + 4 * m * (m - 1) ≤ 2 * m * ((s + d) * (m - 1))) := by
  decide +kernel

/-- [P4] -/
lemma P4 : ∀ m ∈ Finset.range 21, ∀ n ∈ Finset.range 37, 7 ≤ m → n ≤ Nm m → 1 ≤ n → fge m n 1 ∧ (3 ≤ n → fge m n (8 * (m - 1) + 1)) ∧
    (2 * (m - 1) - 2 ≤ n → fge m n (16 * (m - 1) + 9)) := by
  decide +kernel

end SmallM
