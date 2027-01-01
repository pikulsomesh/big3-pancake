import OrderFiveSeven.Checked.LoopC4_p0
import OrderFiveSeven.Checked.LoopC4_p1
import OrderFiveSeven.Checked.LoopC4_p2
import OrderFiveSeven.Checked.LoopC4_p3

/-! Certificates for the closed walk with the letters `bcc`, 4 times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

theorem loopC4_0 : ∃ cs, runL 7 7 [wL [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2]] (((pairsU (lptA [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2])).filter (okP loopC4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 21) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC4_0_0, loopC4_0_1, loopC4_0_2, loopC4_0_3, loopC4_0_4, loopC4_0_5, loopC4_0_6, loopC4_0_7, loopC4_0_8, loopC4_0_9, loopC4_0_10, loopC4_0_11, loopC4_0_12, loopC4_0_13, loopC4_0_14, loopC4_0_15, loopC4_0_16, loopC4_0_17, loopC4_0_18, loopC4_0_19, loopC4_0_20]

theorem loopC4_1 : ∃ cs, runL 7 7 [wL [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2]] (((edgeU [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2] 0).filter (okP loopC4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 27) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC4_1_0, loopC4_1_1, loopC4_1_2, loopC4_1_3, loopC4_1_4, loopC4_1_5, loopC4_1_6, loopC4_1_7, loopC4_1_8, loopC4_1_9, loopC4_1_10, loopC4_1_11, loopC4_1_12, loopC4_1_13, loopC4_1_14, loopC4_1_15, loopC4_1_16, loopC4_1_17, loopC4_1_18, loopC4_1_19, loopC4_1_20, loopC4_1_21, loopC4_1_22, loopC4_1_23, loopC4_1_24, loopC4_1_25, loopC4_1_26]

theorem loopC4_2 : ∃ cs, runL 7 7 [wL [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2]] (((edgeU [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2] 1).filter (okP loopC4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 25) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC4_2_0, loopC4_2_1, loopC4_2_2, loopC4_2_3, loopC4_2_4, loopC4_2_5, loopC4_2_6, loopC4_2_7, loopC4_2_8, loopC4_2_9, loopC4_2_10, loopC4_2_11, loopC4_2_12, loopC4_2_13, loopC4_2_14, loopC4_2_15, loopC4_2_16, loopC4_2_17, loopC4_2_18, loopC4_2_19, loopC4_2_20, loopC4_2_21, loopC4_2_22, loopC4_2_23, loopC4_2_24]

theorem loopC4_3 : ∃ cs, runL 7 7 [wL [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2]] (((edgeU [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2] 2).filter (okP loopC4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 22) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC4_3_0, loopC4_3_1, loopC4_3_2, loopC4_3_3, loopC4_3_4, loopC4_3_5, loopC4_3_6, loopC4_3_7, loopC4_3_8, loopC4_3_9, loopC4_3_10, loopC4_3_11, loopC4_3_12, loopC4_3_13, loopC4_3_14, loopC4_3_15, loopC4_3_16, loopC4_3_17, loopC4_3_18, loopC4_3_19, loopC4_3_20, loopC4_3_21]

theorem loopC4 : LoopC [wL [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2]] loopC4_X [1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2] 3 := ⟨List.mem_cons_self .., by decide +kernel, by decide, by decide +kernel, loopC4_0, fun i hi => by
  interval_cases i
  exacts [loopC4_1, loopC4_2, loopC4_3]⟩

end OrderFiveSeven
