import OrderSix.Lists
import OrderSix.Data.J_6_5

/-! The certificates of the list J 6 5 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J_6_5 : run 6 5 [jw 2 5 6] (listJ 6 5) cJ_6_5 = true := by
  decide +kernel

end OrderSix
