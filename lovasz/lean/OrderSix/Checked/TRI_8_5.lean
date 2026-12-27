import OrderSix.Lists
import OrderSix.Data.TRI_8_5

/-! The certificates of the list TRI 8 5 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000
set_option synthInstance.maxSize 1000

namespace OrderSix

theorem run_TRI_8_5 : run 8 5 [tw 1 1 1, tw 3 3 3, tw 5 5 5, tw 7 7 7] (listT 5) cTRI_8_5 = true := by
  decide +kernel

/-- the numbers in the words that are left -/
lemma key85 : ∀ s < 2 * 5, ∀ t < 2 * 5, ∀ u < 2 * 5,
    tw s t u ∈ [tw 1 1 1, tw 3 3 3, tw 5 5 5, tw 7 7 7] → s % 2 = 1 ∧ t % 2 = 1 ∧ u % 2 = 1 := by
  decide +kernel

end OrderSix
