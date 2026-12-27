import OrderFiveSeven.Checked.Place75_00
import OrderFiveSeven.Checked.Place75_01
import OrderFiveSeven.Checked.Place75_10
import OrderFiveSeven.Checked.Place75_11
import OrderFiveSeven.Checked.Place75_20
import OrderFiveSeven.Checked.Place75_21
import OrderFiveSeven.Checked.Place75_30
import OrderFiveSeven.Checked.Place75_31

/-! All tags for |ac| = 7, |bc| = 5. -/

namespace OrderFiveSeven

theorem tags75_ok : TagsOk 7 5 words75 tags75 := by
  intro x hx u v
  norm_num at hx
  interval_cases x <;> cases u <;> cases v
  exacts [place75_000, place75_001, place75_010, place75_011, place75_100, place75_101, place75_110, place75_111, place75_200, place75_201, place75_210, place75_211, place75_300, place75_301, place75_310, place75_311]

end OrderFiveSeven
