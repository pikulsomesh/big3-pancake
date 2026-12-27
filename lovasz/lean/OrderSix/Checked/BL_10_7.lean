import OrderSix.Lists
import OrderSix.Data.BL_10_7

/-! The certificates of the list BL 10 7 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_BL_10_7 : run 10 7 [] (listB 10 7) cBL_10_7 = true := by
  decide +kernel

end OrderSix
