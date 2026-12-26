import Flips2.Small
import Flips2.Eight
import Flips2.Trees

/-!
# The theorem: flips `n`, `n - 1` and `2`
-/

namespace Flips2

/-- For every `n ≥ 4`, the graph whose vertices are the stacks of `n` pancakes and whose edges are the flips of
the top `n`, `n - 1` and `2` pancakes has a Hamilton cycle. -/
theorem flips_two_hamiltonian (n : ℕ) (hn : 4 ≤ n) :
    ∃ p, ∃ w : (flipGraph n 2).Walk p p, w.IsHamiltonianCycle := by
  by_cases h : 10 ≤ n
  · exact ham_ten h
  · have : n < 10 := by omega
    interval_cases n
    exacts [ham_4, ham_5, ham_6, ham_7, ham_8, ham_nine]

end Flips2
