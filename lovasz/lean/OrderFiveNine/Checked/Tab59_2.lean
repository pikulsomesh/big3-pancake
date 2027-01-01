import OrderFiveNine.Data.Short59

/-! The relations of each pair of short paths are in the table, |ac| = 5, |bc| = 9, part 2. Written by `certificates/short.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

theorem tab59_12 : tabOk 9 tab59 12 = true := by decide +kernel
theorem tab59_13 : tabOk 9 tab59 13 = true := by decide +kernel
theorem tab59_14 : tabOk 9 tab59 14 = true := by decide +kernel
theorem tab59_15 : tabOk 9 tab59 15 = true := by decide +kernel
theorem tab59_16 : tabOk 9 tab59 16 = true := by decide +kernel
theorem tab59_17 : tabOk 9 tab59 17 = true := by decide +kernel

end OrderFiveNine
