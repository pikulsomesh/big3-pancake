import OrderSix.Lists
import OrderSix.Data.J3_6_7

/-! The certificates of the list J 6 7, i = 3, are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J3_6_7 : run 6 7 [] (listI 3 7) cJ3_6_7 = true := by
  decide +kernel

end OrderSix
