import OrderFiveSeven.Checked.LoopC2_p0
import OrderFiveSeven.Checked.LoopC2_p1
import OrderFiveSeven.Checked.LoopC2_p2
import OrderFiveSeven.Checked.LoopC2_p3

/-! Certificates for the closed walk with the letters `bcbcc`, 2 times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

theorem loopC2_0 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] (((pairsU (lptA [1, 2, 1, 2, 2, 1, 2, 1, 2, 2])).filter (okP loopC2_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 12) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC2_0_0, loopC2_0_1, loopC2_0_2, loopC2_0_3, loopC2_0_4, loopC2_0_5, loopC2_0_6, loopC2_0_7, loopC2_0_8, loopC2_0_9, loopC2_0_10, loopC2_0_11]

theorem loopC2_1 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] (((edgeU [1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 0).filter (okP loopC2_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 22) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC2_1_0, loopC2_1_1, loopC2_1_2, loopC2_1_3, loopC2_1_4, loopC2_1_5, loopC2_1_6, loopC2_1_7, loopC2_1_8, loopC2_1_9, loopC2_1_10, loopC2_1_11, loopC2_1_12, loopC2_1_13, loopC2_1_14, loopC2_1_15, loopC2_1_16, loopC2_1_17, loopC2_1_18, loopC2_1_19, loopC2_1_20, loopC2_1_21]

theorem loopC2_2 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] (((edgeU [1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 1).filter (okP loopC2_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 20) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC2_2_0, loopC2_2_1, loopC2_2_2, loopC2_2_3, loopC2_2_4, loopC2_2_5, loopC2_2_6, loopC2_2_7, loopC2_2_8, loopC2_2_9, loopC2_2_10, loopC2_2_11, loopC2_2_12, loopC2_2_13, loopC2_2_14, loopC2_2_15, loopC2_2_16, loopC2_2_17, loopC2_2_18, loopC2_2_19]

theorem loopC2_3 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] (((edgeU [1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 2).filter (okP loopC2_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 17) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC2_3_0, loopC2_3_1, loopC2_3_2, loopC2_3_3, loopC2_3_4, loopC2_3_5, loopC2_3_6, loopC2_3_7, loopC2_3_8, loopC2_3_9, loopC2_3_10, loopC2_3_11, loopC2_3_12, loopC2_3_13, loopC2_3_14, loopC2_3_15, loopC2_3_16]

theorem loopC2_4 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] (((edgeU [1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 3).filter (okP loopC2_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 15) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC2_4_0, loopC2_4_1, loopC2_4_2, loopC2_4_3, loopC2_4_4, loopC2_4_5, loopC2_4_6, loopC2_4_7, loopC2_4_8, loopC2_4_9, loopC2_4_10, loopC2_4_11, loopC2_4_12, loopC2_4_13, loopC2_4_14]

theorem loopC2_5 : ∃ cs, runL 7 7 [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] (((edgeU [1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 4).filter (okP loopC2_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 13) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopC2_5_0, loopC2_5_1, loopC2_5_2, loopC2_5_3, loopC2_5_4, loopC2_5_5, loopC2_5_6, loopC2_5_7, loopC2_5_8, loopC2_5_9, loopC2_5_10, loopC2_5_11, loopC2_5_12]

theorem loopC2 : LoopC [wL [1, 2, 1, 2, 2, 1, 2, 1, 2, 2]] loopC2_X [1, 2, 1, 2, 2, 1, 2, 1, 2, 2] 5 := ⟨List.mem_cons_self .., by decide +kernel, by decide, by decide +kernel, loopC2_0, fun i hi => by
  interval_cases i
  exacts [loopC2_1, loopC2_2, loopC2_3, loopC2_4, loopC2_5]⟩

end OrderFiveSeven
