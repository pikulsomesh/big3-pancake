import OrderSix.Lists
import OrderSix.Data.OV_5_6

/-! The certificates of the list OV 5 6 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_OV_5_6 : run 5 6 [] (listO 5) cOV_5_6 = true := by
  decide +kernel

end OrderSix
