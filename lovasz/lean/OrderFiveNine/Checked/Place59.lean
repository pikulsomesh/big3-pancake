import OrderFiveNine.Checked.Place59_0
import OrderFiveNine.Checked.Place59_1
import OrderFiveNine.Checked.Place59_2
import OrderFiveNine.Checked.Place59_3
import OrderFiveNine.Checked.Place59_4
import OrderFiveNine.Checked.Place59_5

/-! All tags for |ac| = 5, |bc| = 9. Written by `certificates/places.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

theorem tags59_ok : TagsOk 5 9 words59 tags59 := by
  intro x hx u v
  norm_num at hx
  interval_cases x <;> cases u <;> cases v
  exacts [place59_000, place59_001, place59_010, place59_011, place59_100, place59_101, place59_110, place59_111, place59_200, place59_201, place59_210, place59_211]

end OrderFiveNine
