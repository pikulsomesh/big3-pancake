import OrderSix.Lists
import OrderSix.Data.OV_7_8

/-! The certificates of the list OV 7 8 are checked by the kernel of Lean. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_OV_7_8 : run 7 8 [ow 9 9] (listO 7) cOV_7_8 = true := by
  decide +kernel

end OrderSix
