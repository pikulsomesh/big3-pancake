import OrderFiveSeven.Checked.Place77_00
import OrderFiveSeven.Checked.Place77_01
import OrderFiveSeven.Checked.Place77_10
import OrderFiveSeven.Checked.Place77_11
import OrderFiveSeven.Checked.Place77_20
import OrderFiveSeven.Checked.Place77_21
import OrderFiveSeven.Checked.Place77_30
import OrderFiveSeven.Checked.Place77_31

/-! All tags for |ac| = 7, |bc| = 7. -/

namespace OrderFiveSeven

theorem tags77_ok : TagsOk 7 7 words77 tags77 := by
  intro x hx u v
  norm_num at hx
  interval_cases x <;> cases u <;> cases v
  exacts [place77_000, place77_001, place77_010, place77_011, place77_100, place77_101, place77_110, place77_111, place77_200, place77_201, place77_210, place77_211, place77_300, place77_301, place77_310, place77_311]

end OrderFiveSeven
