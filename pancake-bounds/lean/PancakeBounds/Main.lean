import PancakeBounds.Lower

/-! # Both bounds together -/

namespace Pancake

/-- `13 n / 12 - 169 / 12 ≤ P n ≤ (5 n + 5) / 3` for every `n` -/
theorem P_bounds (n : ℕ) : 13 * n ≤ 12 * P n + 169 ∧ 3 * P n ≤ 5 * n + 5 :=
  ⟨P_lower_linear n, P_upper n⟩

end Pancake
