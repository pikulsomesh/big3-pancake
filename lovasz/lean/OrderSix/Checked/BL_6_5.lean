import OrderSix.Lists
import OrderSix.Data.BL_6_5

/-! The certificates of the list BL 6 5 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_BL_6_5 : run 6 5 [] (listB 6 5) cBL_6_5 = true := by
  decide +kernel

end OrderSix
