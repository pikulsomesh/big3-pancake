import OrderSix.Lists
import OrderSix.Data.J3_6_8

/-! The certificates of the list J 6 8, i = 3, are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J3_6_8 : run 6 8 [] (listI 3 8) cJ3_6_8 = true := by
  decide +kernel

end OrderSix
