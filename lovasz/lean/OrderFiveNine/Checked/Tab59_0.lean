import OrderFiveNine.Data.Short59

/-! The relations of each pair of short paths are in the table, |ac| = 5, |bc| = 9, part 0. Written by `certificates/short.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

theorem tab59_0 : tabOk 9 tab59 0 = true := by decide +kernel
theorem tab59_1 : tabOk 9 tab59 1 = true := by decide +kernel
theorem tab59_2 : tabOk 9 tab59 2 = true := by decide +kernel
theorem tab59_3 : tabOk 9 tab59 3 = true := by decide +kernel
theorem tab59_4 : tabOk 9 tab59 4 = true := by decide +kernel
theorem tab59_5 : tabOk 9 tab59 5 = true := by decide +kernel

end OrderFiveNine
