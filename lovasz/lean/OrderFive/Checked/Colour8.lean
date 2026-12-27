import OrderFive.Colour

/-! The check of the colours for the sets number 8 9 10. -/

set_option maxRecDepth 100000

namespace OrderFive

theorem set8_ok : setOk 8 = true := by decide +kernel

theorem set9_ok : setOk 9 = true := by decide +kernel

theorem set10_ok : setOk 10 = true := by decide +kernel

end OrderFive
