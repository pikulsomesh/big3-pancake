import OrderSix.Lists
import OrderSix.Data.BL_8_7

/-! The certificates of the list BL 8 7 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_BL_8_7 : run 8 7 [] (listB 8 7) cBL_8_7 = true := by
  decide +kernel

end OrderSix
