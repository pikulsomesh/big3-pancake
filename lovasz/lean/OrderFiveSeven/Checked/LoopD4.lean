import OrderFiveSeven.Checked.LoopD4_p0
import OrderFiveSeven.Checked.LoopD4_p1
import OrderFiveSeven.Checked.LoopD4_p2
import OrderFiveSeven.Checked.LoopD4_p3
import OrderFiveSeven.Checked.LoopD4_p4
import OrderFiveSeven.Checked.LoopD4_p5
import OrderFiveSeven.Checked.LoopD4_p6
import OrderFiveSeven.Checked.LoopD4_p7
import OrderFiveSeven.Checked.LoopD4_p8
import OrderFiveSeven.Checked.LoopD4_p9
import OrderFiveSeven.Checked.LoopD4_p10
import OrderFiveSeven.Checked.LoopD4_p11

/-! Certificates for the closed walk with the letters `bccc`, 4 times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

theorem loopD4_0 : ∃ cs, runL 7 7 [wL [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2]] (((pairsU (lptA [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2])).filter (okP loopD4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 49) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopD4_0_0, loopD4_0_1, loopD4_0_2, loopD4_0_3, loopD4_0_4, loopD4_0_5, loopD4_0_6, loopD4_0_7, loopD4_0_8, loopD4_0_9, loopD4_0_10, loopD4_0_11, loopD4_0_12, loopD4_0_13, loopD4_0_14, loopD4_0_15, loopD4_0_16, loopD4_0_17, loopD4_0_18, loopD4_0_19, loopD4_0_20, loopD4_0_21, loopD4_0_22, loopD4_0_23, loopD4_0_24, loopD4_0_25, loopD4_0_26, loopD4_0_27, loopD4_0_28, loopD4_0_29, loopD4_0_30, loopD4_0_31, loopD4_0_32, loopD4_0_33, loopD4_0_34, loopD4_0_35, loopD4_0_36, loopD4_0_37, loopD4_0_38, loopD4_0_39, loopD4_0_40, loopD4_0_41, loopD4_0_42, loopD4_0_43, loopD4_0_44, loopD4_0_45, loopD4_0_46, loopD4_0_47, loopD4_0_48]

theorem loopD4_1 : ∃ cs, runL 7 7 [wL [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2]] (((edgeU [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2] 0).filter (okP loopD4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 37) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopD4_1_0, loopD4_1_1, loopD4_1_2, loopD4_1_3, loopD4_1_4, loopD4_1_5, loopD4_1_6, loopD4_1_7, loopD4_1_8, loopD4_1_9, loopD4_1_10, loopD4_1_11, loopD4_1_12, loopD4_1_13, loopD4_1_14, loopD4_1_15, loopD4_1_16, loopD4_1_17, loopD4_1_18, loopD4_1_19, loopD4_1_20, loopD4_1_21, loopD4_1_22, loopD4_1_23, loopD4_1_24, loopD4_1_25, loopD4_1_26, loopD4_1_27, loopD4_1_28, loopD4_1_29, loopD4_1_30, loopD4_1_31, loopD4_1_32, loopD4_1_33, loopD4_1_34, loopD4_1_35, loopD4_1_36]

theorem loopD4_2 : ∃ cs, runL 7 7 [wL [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2]] (((edgeU [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2] 1).filter (okP loopD4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 35) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopD4_2_0, loopD4_2_1, loopD4_2_2, loopD4_2_3, loopD4_2_4, loopD4_2_5, loopD4_2_6, loopD4_2_7, loopD4_2_8, loopD4_2_9, loopD4_2_10, loopD4_2_11, loopD4_2_12, loopD4_2_13, loopD4_2_14, loopD4_2_15, loopD4_2_16, loopD4_2_17, loopD4_2_18, loopD4_2_19, loopD4_2_20, loopD4_2_21, loopD4_2_22, loopD4_2_23, loopD4_2_24, loopD4_2_25, loopD4_2_26, loopD4_2_27, loopD4_2_28, loopD4_2_29, loopD4_2_30, loopD4_2_31, loopD4_2_32, loopD4_2_33, loopD4_2_34]

theorem loopD4_3 : ∃ cs, runL 7 7 [wL [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2]] (((edgeU [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2] 2).filter (okP loopD4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 32) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopD4_3_0, loopD4_3_1, loopD4_3_2, loopD4_3_3, loopD4_3_4, loopD4_3_5, loopD4_3_6, loopD4_3_7, loopD4_3_8, loopD4_3_9, loopD4_3_10, loopD4_3_11, loopD4_3_12, loopD4_3_13, loopD4_3_14, loopD4_3_15, loopD4_3_16, loopD4_3_17, loopD4_3_18, loopD4_3_19, loopD4_3_20, loopD4_3_21, loopD4_3_22, loopD4_3_23, loopD4_3_24, loopD4_3_25, loopD4_3_26, loopD4_3_27, loopD4_3_28, loopD4_3_29, loopD4_3_30, loopD4_3_31]

theorem loopD4_4 : ∃ cs, runL 7 7 [wL [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2]] (((edgeU [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2] 3).filter (okP loopD4_X)).map fun w => [w]) cs = true := runL_parts (n := 40) (q := 30) (by decide +kernel) fun j hj => by
  interval_cases j
  exacts [loopD4_4_0, loopD4_4_1, loopD4_4_2, loopD4_4_3, loopD4_4_4, loopD4_4_5, loopD4_4_6, loopD4_4_7, loopD4_4_8, loopD4_4_9, loopD4_4_10, loopD4_4_11, loopD4_4_12, loopD4_4_13, loopD4_4_14, loopD4_4_15, loopD4_4_16, loopD4_4_17, loopD4_4_18, loopD4_4_19, loopD4_4_20, loopD4_4_21, loopD4_4_22, loopD4_4_23, loopD4_4_24, loopD4_4_25, loopD4_4_26, loopD4_4_27, loopD4_4_28, loopD4_4_29]

theorem loopD4 : LoopC [wL [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2]] loopD4_X [1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2] 4 := ⟨List.mem_cons_self .., by decide +kernel, by decide, by decide +kernel, loopD4_0, fun i hi => by
  interval_cases i
  exacts [loopD4_1, loopD4_2, loopD4_3, loopD4_4]⟩

end OrderFiveSeven
