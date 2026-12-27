import OrderSix.Lists
import OrderSix.Data.OV_5_8

/-! The certificates of the list OV 5 8 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_OV_5_8 : run 5 8 [] (listO 5) cOV_5_8 = true := by
  decide +kernel

end OrderSix
