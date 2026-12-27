import OrderFive.Colour

/-! The check of the colours for the sets number 0 1 2 3. -/

set_option maxRecDepth 100000

namespace OrderFive

theorem set0_ok : setOk 0 = true := by decide +kernel

theorem set1_ok : setOk 1 = true := by decide +kernel

theorem set2_ok : setOk 2 = true := by decide +kernel

theorem set3_ok : setOk 3 = true := by decide +kernel

end OrderFive
