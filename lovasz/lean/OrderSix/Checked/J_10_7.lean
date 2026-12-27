import OrderSix.Lists
import OrderSix.Data.J_10_7

/-! The certificates of the list J 10 7 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_J_10_7 : run 10 7 [] (listJ 10 7) cJ_10_7 = true := by
  decide +kernel

end OrderSix
