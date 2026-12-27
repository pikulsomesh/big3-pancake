import OrderSix.Lists
import OrderSix.Data.J_8_5

/-! The certificates of the list J 8 5 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J_8_5 : run 8 5 [] (listJ 8 5) cJ_8_5 = true := by
  decide +kernel

end OrderSix
