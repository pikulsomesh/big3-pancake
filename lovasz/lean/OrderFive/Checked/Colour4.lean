import OrderFive.Colour

/-! The check of the colours for the sets number 4 5 6 7. -/

set_option maxRecDepth 100000

namespace OrderFive

theorem set4_ok : setOk 4 = true := by decide +kernel

theorem set5_ok : setOk 5 = true := by decide +kernel

theorem set6_ok : setOk 6 = true := by decide +kernel

theorem set7_ok : setOk 7 = true := by decide +kernel

end OrderFive
