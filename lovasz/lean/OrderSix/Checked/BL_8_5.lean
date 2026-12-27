import OrderSix.Lists
import OrderSix.Data.BL_8_5

/-! The certificates of the list BL 8 5 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_BL_8_5 : run 8 5 [] (listB 8 5) cBL_8_5 = true := by
  decide +kernel

end OrderSix
