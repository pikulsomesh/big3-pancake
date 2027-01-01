import OrderFiveNine.Data.Short59
import OrderFiveNine.Checked.Tab59_0
import OrderFiveNine.Checked.Tab59_1
import OrderFiveNine.Checked.Tab59_2
import OrderFiveNine.Checked.One59_00
import OrderFiveNine.Checked.One59_01
import OrderFiveNine.Checked.One59_02
import OrderFiveNine.Checked.One59_03
import OrderFiveNine.Checked.One59_04
import OrderFiveNine.Checked.One59_05
import OrderFiveNine.Checked.One59_06
import OrderFiveNine.Checked.One59_07
import OrderFiveNine.Checked.One59_08
import OrderFiveNine.Checked.One59_09
import OrderFiveNine.Checked.One59_10
import OrderFiveNine.Checked.One59_11
import OrderFiveNine.Checked.One59_12
import OrderFiveNine.Checked.One59_13
import OrderFiveNine.Checked.One59_14
import OrderFiveNine.Checked.One59_15
import OrderFiveNine.Checked.One59_16
import OrderFiveNine.Checked.One59_17
import OrderFiveNine.Checked.One59_18
import OrderFiveNine.Checked.One59_19
import OrderFiveNine.Checked.One59_20
import OrderFiveNine.Checked.One59_21
import OrderFiveNine.Checked.One59_22

/-! The table of the relations with 3 or 4 letters `a` for |ac| = 5, |bc| = 9. Written by `certificates/short.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveNine

def ex59 : List ℕ := ex59_00 ++ ex59_01 ++ ex59_02 ++ ex59_03 ++ ex59_04 ++ ex59_05 ++ ex59_06 ++ ex59_07 ++ ex59_08 ++ ex59_09 ++ ex59_10 ++ ex59_11 ++ ex59_12 ++ ex59_13 ++ ex59_14 ++ ex59_15 ++ ex59_16 ++ ex59_17 ++ ex59_18 ++ ex59_19 ++ ex59_20 ++ ex59_21 ++ ex59_22
theorem ex59_eq : tab59.ex = bits ex59 := by decide +kernel
theorem cnt59_ok : cnt59 = (List.range tab59.opens.length).map fun i => (List.range (2 * 9)).map (cnt tab59 i) := by decide +kernel

theorem tab59_dat : TabD 5 9 tab59 cnt59 where
  ex O n h := by
    rw [bit_eq, ex59_eq, testBit_bits, ex59] at h
    simp only [List.mem_append] at h
    rcases h with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    exacts [certs_num O ex59_00_ok n h, certs_num O ex59_01_ok n h, certs_num O ex59_02_ok n h, certs_num O ex59_03_ok n h, certs_num O ex59_04_ok n h, certs_num O ex59_05_ok n h, certs_num O ex59_06_ok n h, certs_num O ex59_07_ok n h, certs_num O ex59_08_ok n h, certs_num O ex59_09_ok n h, certs_num O ex59_10_ok n h, certs_num O ex59_11_ok n h, certs_num O ex59_12_ok n h, certs_num O ex59_13_ok n h, certs_num O ex59_14_ok n h, certs_num O ex59_15_ok n h, certs_num O ex59_16_ok n h, certs_num O ex59_17_ok n h, certs_num O ex59_18_ok n h, certs_num O ex59_19_ok n h, certs_num O ex59_20_ok n h, certs_num O ex59_21_ok n h, certs_num O ex59_22_ok n h]
  tab z hz := by
    interval_cases z
    exacts [tab59_0, tab59_1, tab59_2, tab59_3, tab59_4, tab59_5, tab59_6, tab59_7, tab59_8, tab59_9, tab59_10, tab59_11, tab59_12, tab59_13, tab59_14, tab59_15, tab59_16, tab59_17]
  cnt := cnt59_ok

end OrderFiveNine
