import OrderFiveNine.Cases
import OrderFiveNine.Data.Places95

/-! The exits of the loop are joined, |ac| = 9, |bc| = 5, case 0. Written by `certificates/links.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

theorem joined95_0 : Joined 9 5 tags95 [0, 1, 5, 18] [] :=
  ⟨[], (false, 2), (true, 2), [(.B false 1, true), (.C false 1, true), (.B false 2, true), (.C false 2, true), (.B false 3, true), (.F2, false)], [.B false 1, .F2, .C false 1, .B false 3, .B false 2], [.B true 1, .F1, .C true 1, .B true 4, .B true 2, .C true 3, .B true 3], by decide +kernel,
    by simp⟩

end OrderFiveNine
