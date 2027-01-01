import OrderFiveNine.Checked.Place95_0
import OrderFiveNine.Checked.Place95_1

/-! All tags for |ac| = 9, |bc| = 5. Written by `certificates/places.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

theorem tags95_ok : TagsOk 9 5 words95 tags95 := by
  intro x hx u v
  norm_num at hx
  interval_cases x <;> cases u <;> cases v
  exacts [place95_000, place95_001, place95_010, place95_011, place95_100, place95_101, place95_110, place95_111, place95_200, place95_201, place95_210, place95_211, place95_300, place95_301, place95_310, place95_311, place95_400, place95_401, place95_410, place95_411]

end OrderFiveNine
