import OrderSix.Lists
import OrderSix.Data.J_8_7

/-! The certificates of the list J 8 7 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J_8_7 : run 8 7 [jw 3 9 10, jw 3 11 12] (listJ 8 7) cJ_8_7 = true := by
  decide +kernel

end OrderSix
