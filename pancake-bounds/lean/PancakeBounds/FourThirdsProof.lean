import PancakeBounds.JoiningProof
import PancakeBounds.PlanMain

/-!
# The 4/3 upper bound of Qin, Sun and Wang

`four_thirds`: for every `ε > 0` there is a constant `C` with `P n ≤ (4/3 + ε) n + C` for all `n`. This is
Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200); the theorem and the plan of the proof are theirs. The three parts are
`batching` (their Section 6), `joining` (Section 5) and `fourThirds_of_joining` (Sections 3 and 4).
-/

namespace Pancake

/-- **Theorem 1 of Qin, Sun and Wang.** -/
theorem four_thirds (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, ∀ n : ℕ, (P n : ℚ) ≤ (4 / 3 + ε) * n + C :=
  FT.fourThirds_of_joining FT.joining ε hε

end Pancake
