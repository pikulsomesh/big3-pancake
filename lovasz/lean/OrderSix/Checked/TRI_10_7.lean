import OrderSix.Lists
import OrderSix.Data.TRI_10_7

/-! The certificates of the list TRI 10 7 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 1000

namespace OrderSix

theorem run_TRI_10_7 : run 10 7 [tw 1 1 1, tw 3 3 3, tw 3 8 6, tw 4 7 10, tw 5 5 5, tw 7 7 7, tw 9 9 9, tw 11 11 11] (listT 7) cTRI_10_7 = true := by
  decide +kernel

/-- the numbers in the words that are left -/
lemma key107 : ∀ s < 2 * 7, ∀ t < 2 * 7, ∀ u < 2 * 7, tw s t u ∈ [tw 1 1 1, tw 3 3 3, tw 3 8 6, tw 4 7 10,
      tw 5 5 5, tw 7 7 7, tw 9 9 9, tw 11 11 11] → s = 1 ∧ t = 1 ∧ u = 1 ∨
        (s ∈ [3, 5, 7, 9, 11] ∧ t = s ∧ u = s) ∨ (s = 3 ∧ t = 8 ∧ u = 6) ∨ (s = 4 ∧ t = 7 ∧ u = 10) := by
  decide +kernel

end OrderSix
