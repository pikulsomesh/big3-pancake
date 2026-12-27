import OrderSix.Lists
import OrderSix.Data.SHORT

/-! The certificates of the list SHORT are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_SHORT_6 : check (base 7 6 ++ [ow 9 9]) [0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2] (cSHORT.getD 0 ⟨0,0,0,0,0,0,0⟩) = true := by
  decide +kernel
theorem run_SHORT_8 : check (base 7 8 ++ [ow 9 9]) [0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2] (cSHORT.getD 1 ⟨0,0,0,0,0,0,0⟩) = true := by
  decide +kernel

end OrderSix
