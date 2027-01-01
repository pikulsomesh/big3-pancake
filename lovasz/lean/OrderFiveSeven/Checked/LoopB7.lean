import OrderFiveSeven.Checked.LoopB7_p0
import OrderFiveSeven.Checked.LoopB7_p1
import OrderFiveSeven.Checked.LoopB7_p2

/-! Certificates for the closed walk with the letters `bc`, 7 times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

theorem loopB7_0 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]] (((pairsU (lptA [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2])).filter (okP loopB7_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 16) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopB7_0_0, loopB7_0_1, loopB7_0_2, loopB7_0_3, loopB7_0_4, loopB7_0_5, loopB7_0_6, loopB7_0_7, loopB7_0_8, loopB7_0_9, loopB7_0_10, loopB7_0_11, loopB7_0_12, loopB7_0_13, loopB7_0_14, loopB7_0_15]

theorem loopB7_1 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]] (((edgeU [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2] 0).filter (okP loopB7_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 32) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopB7_1_0, loopB7_1_1, loopB7_1_2, loopB7_1_3, loopB7_1_4, loopB7_1_5, loopB7_1_6, loopB7_1_7, loopB7_1_8, loopB7_1_9, loopB7_1_10, loopB7_1_11, loopB7_1_12, loopB7_1_13, loopB7_1_14, loopB7_1_15, loopB7_1_16, loopB7_1_17, loopB7_1_18, loopB7_1_19, loopB7_1_20, loopB7_1_21, loopB7_1_22, loopB7_1_23, loopB7_1_24, loopB7_1_25, loopB7_1_26, loopB7_1_27, loopB7_1_28, loopB7_1_29, loopB7_1_30, loopB7_1_31]

theorem loopB7_2 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]] (((edgeU [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2] 1).filter (okP loopB7_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 30) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopB7_2_0, loopB7_2_1, loopB7_2_2, loopB7_2_3, loopB7_2_4, loopB7_2_5, loopB7_2_6, loopB7_2_7, loopB7_2_8, loopB7_2_9, loopB7_2_10, loopB7_2_11, loopB7_2_12, loopB7_2_13, loopB7_2_14, loopB7_2_15, loopB7_2_16, loopB7_2_17, loopB7_2_18, loopB7_2_19, loopB7_2_20, loopB7_2_21, loopB7_2_22, loopB7_2_23, loopB7_2_24, loopB7_2_25, loopB7_2_26, loopB7_2_27, loopB7_2_28, loopB7_2_29]

theorem loopB7 : LoopC [wL [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]] loopB7_X [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2] 2 := ⟨List.mem_cons_self .., by decide +kernel, by decide, by decide +kernel, loopB7_0, fun i hi => by
  interval_cases i
  exacts [loopB7_1, loopB7_2]⟩

end OrderFiveSeven
