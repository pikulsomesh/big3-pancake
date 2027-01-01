import PancakeBounds.ThreeBelow
import PancakeBounds.ThreeHold

/-!
# Fewer than `4n/3` flips for every stack

`below_four_thirds`: there are `δ > 0` and `C` such that every stack of `n` pancakes can be sorted with at most `(4/3 - δ) n + C` prefix reversals.
No value of `δ` is computed; the proof gives an extremely small one. Nothing is assumed: the group rules are `rules_hold`, the counting part is
`many_places`, the plan is `Dat.plan`, and the finite lists are checked by the kernel.
-/

namespace Pancake

/-- **The pancake number is at most `(4/3 - δ) n + C` for a fixed `δ > 0`.** -/
theorem below_four_thirds : ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (P n : ℚ) ≤ (4 / 3 - δ) * n + C :=
  Three.below Three.rules_hold

/-- the same, said for stacks: `flips ks s` carries out the flips `ks` one after the other -/
theorem sort_below_four_thirds : ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ (n : ℕ) (s : List ℕ), s.Perm (List.range n) →
    ∃ ks : List ℕ, flips ks s = List.range n ∧ (ks.length : ℚ) ≤ (4 / 3 - δ) * n + C := by
  obtain ⟨δ, h0, C, h⟩ := below_four_thirds
  refine ⟨δ, h0, C, fun n s hs => ?_⟩
  obtain ⟨ks, h1, h2⟩ := sortsIn_P n s hs
  exact ⟨ks, h2, (Nat.cast_le.2 h1).trans (h n)⟩

end Pancake
