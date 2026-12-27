import OrderFive.Data.PowerB
import OrderFive.Power
import OrderFive.Checked.G9

/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

theorem tenth10 (hR : ∀ v ∈ invRel (places.getD 10 []), ev a b c v = 1) : ev a b c (tpow false 10) ∈ Subgroup.closure {b, c} :=
  big_coset O (A := powB0) (n := powB0_n) (S := powB0_S) (by decide +kernel) hR

theorem pow10_false5 (hR : ∀ v ∈ powW 10 false 5, ev a b c v = 1) : False :=
  big_false O (y := powB1_y) (by decide +kernel) (A := powB1) (n := powB1_n) (S := powB1_S) (by decide +kernel) hR

theorem pow10_false4 (hR : ∀ v ∈ powW 10 false 4, ev a b c v = 1) : False :=
  big_false O (y := powB2_y) (by decide +kernel) (A := powB2) (n := powB2_n) (S := powB2_S) (by decide +kernel) hR

theorem pow10_false3 (hR : ∀ v ∈ powW 10 false 3, ev a b c v = 1) : False :=
  big_false O (y := powB3_y) (by decide +kernel) (A := powB3) (n := powB3_n) (S := powB3_S) (by decide +kernel) hR

theorem pow10_false2 (hR : ∀ v ∈ powW 10 false 2, ev a b c v = 1) : False :=
  big_false O (y := powB4_y) (by decide +kernel) (A := powB4) (n := powB4_n) (S := powB4_S) (by decide +kernel) hR

theorem pow10_false1 (hR : ∀ v ∈ powW 10 false 1, ev a b c v = 1) : ev a b c (R9.getD 0 []) = 1 :=
  big_elem O (A := powB5) (n := powB5_n) (S := powB5_S) (by decide +kernel) hR

theorem pow10_true0 (hR : ∀ v ∈ powW 10 true 0, ev a b c v = 1) : False :=
  big_false O (y := powB6_y) (by decide +kernel) (A := powB6) (n := powB6_n) (S := powB6_S) (by decide +kernel) hR

theorem pow10_true1 (hR : ∀ v ∈ powW 10 true 1, ev a b c v = 1) : False :=
  big_false O (y := powB7_y) (by decide +kernel) (A := powB7) (n := powB7_n) (S := powB7_S) (by decide +kernel) hR

theorem pow10_true2 (hR : ∀ v ∈ powW 10 true 2, ev a b c v = 1) : False :=
  big_false O (y := powB8_y) (by decide +kernel) (A := powB8) (n := powB8_n) (S := powB8_S) (by decide +kernel) hR

theorem pow10_true3 (hR : ∀ v ∈ powW 10 true 3, ev a b c v = 1) : False :=
  big_false O (y := powB9_y) (by decide +kernel) (A := powB9) (n := powB9_n) (S := powB9_S) (by decide +kernel) hR

theorem pow10_true4 (hR : ∀ v ∈ powW 10 true 4, ev a b c v = 1) : ev a b c (R9.getD 0 []) = 1 :=
  big_elem O (A := powB10) (n := powB10_n) (S := powB10_S) (by decide +kernel) hR

end OrderFive
