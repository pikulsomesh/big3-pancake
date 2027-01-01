import OrderFiveNine.Data.Short59

/-! The relations of each pair of short paths are in the table, |ac| = 5, |bc| = 9, part 1. Written by `certificates/short.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

theorem tab59_6 : tabOk 9 tab59 6 = true := by decide +kernel
theorem tab59_7 : tabOk 9 tab59 7 = true := by decide +kernel
theorem tab59_8 : tabOk 9 tab59 8 = true := by decide +kernel
theorem tab59_9 : tabOk 9 tab59 9 = true := by decide +kernel
theorem tab59_10 : tabOk 9 tab59 10 = true := by decide +kernel
theorem tab59_11 : tabOk 9 tab59 11 = true := by decide +kernel

end OrderFiveNine
