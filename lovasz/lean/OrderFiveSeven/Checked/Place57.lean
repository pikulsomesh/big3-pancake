import OrderFiveSeven.Checked.Place57_00
import OrderFiveSeven.Checked.Place57_01
import OrderFiveSeven.Checked.Place57_10
import OrderFiveSeven.Checked.Place57_11
import OrderFiveSeven.Checked.Place57_20
import OrderFiveSeven.Checked.Place57_21

/-! All tags for |ac| = 5, |bc| = 7. -/

namespace OrderFiveSeven

theorem tags57_ok : TagsOk 5 7 words57 tags57 := by
  intro x hx u v
  norm_num at hx
  interval_cases x <;> cases u <;> cases v
  exacts [place57_000, place57_001, place57_010, place57_011, place57_100, place57_101, place57_110, place57_111, place57_200, place57_201, place57_210, place57_211]

end OrderFiveSeven
