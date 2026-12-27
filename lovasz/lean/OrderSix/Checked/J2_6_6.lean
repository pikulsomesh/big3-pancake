import OrderSix.Lists
import OrderSix.Data.J2_6_6

/-! The certificates of the list J 6 6, i = 2, are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J2_6_6 : run 6 6 [] (listI 2 6) cJ2_6_6 = true := by
  decide +kernel

end OrderSix
