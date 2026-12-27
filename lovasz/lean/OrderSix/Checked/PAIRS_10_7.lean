import OrderSix.Lists
import OrderSix.Data.PAIRS_10_7

/-! The certificates of the list PAIRS 10 7 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

/-- `(as)³ = 1` for five reflections `s`, against each of the two other relations, and these two together -/
def pairs107 : List (List ℕ × List ℕ) :=
  ([3, 5, 7, 9, 11].flatMap fun x => [(tw x x x, tw 4 7 10), (tw x x x, tw 3 8 6)]) ++ [(tw 4 7 10, tw 3 8 6)]

theorem run_PAIRS_10_7 : run2 10 7 pairs107 cPAIRS_10_7 = true := by
  decide +kernel

lemma pairs_mem : ∀ x ∈ [3, 5, 7, 9, 11], (tw x x x, tw 4 7 10) ∈ pairs107 ∧ (tw x x x, tw 3 8 6) ∈ pairs107 := by
  decide +kernel

end OrderSix
