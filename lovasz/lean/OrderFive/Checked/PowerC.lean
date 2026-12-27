import OrderFive.Data.PowerC
import OrderFive.Power
import OrderFive.Checked.G9

/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

theorem tenth11 (hR : ∀ v ∈ invRel (places.getD 11 []), ev a b c v = 1) : ev a b c (tpow false 10) ∈ Subgroup.closure {b, c} :=
  big_coset O (A := powC0) (n := powC0_n) (S := powC0_S) (by decide +kernel) hR

theorem pow11_false5 (hR : ∀ v ∈ powW 11 false 5, ev a b c v = 1) : False :=
  big_false O (y := powC1_y) (by decide +kernel) (A := powC1) (n := powC1_n) (S := powC1_S) (by decide +kernel) hR

theorem pow11_false4 (hR : ∀ v ∈ powW 11 false 4, ev a b c v = 1) : False :=
  big_false O (y := powC2_y) (by decide +kernel) (A := powC2) (n := powC2_n) (S := powC2_S) (by decide +kernel) hR

theorem pow11_false3 (hR : ∀ v ∈ powW 11 false 3, ev a b c v = 1) : ev a b c (R9.getD 0 []) = 1 :=
  big_elem O (A := powC3) (n := powC3_n) (S := powC3_S) (by decide +kernel) hR

theorem pow11_false2 (hR : ∀ v ∈ powW 11 false 2, ev a b c v = 1) : False :=
  big_false O (y := powC4_y) (by decide +kernel) (A := powC4) (n := powC4_n) (S := powC4_S) (by decide +kernel) hR

theorem pow11_false1 (hR : ∀ v ∈ powW 11 false 1, ev a b c v = 1) : False :=
  big_false O (y := powC5_y) (by decide +kernel) (A := powC5) (n := powC5_n) (S := powC5_S) (by decide +kernel) hR

theorem pow11_true0 (hR : ∀ v ∈ powW 11 true 0, ev a b c v = 1) : False :=
  big_false O (y := powC6_y) (by decide +kernel) (A := powC6) (n := powC6_n) (S := powC6_S) (by decide +kernel) hR

theorem pow11_true1 (hR : ∀ v ∈ powW 11 true 1, ev a b c v = 1) : False :=
  big_false O (y := powC7_y) (by decide +kernel) (A := powC7) (n := powC7_n) (S := powC7_S) (by decide +kernel) hR

theorem pow11_true2 (hR : ∀ v ∈ powW 11 true 2, ev a b c v = 1) : ev a b c (R9.getD 0 []) = 1 :=
  big_elem O (A := powC8) (n := powC8_n) (S := powC8_S) (by decide +kernel) hR

theorem pow11_true3 (hR : ∀ v ∈ powW 11 true 3, ev a b c v = 1) : False :=
  big_false O (y := powC9_y) (by decide +kernel) (A := powC9) (n := powC9_n) (S := powC9_S) (by decide +kernel) hR

theorem pow11_true4 (hR : ∀ v ∈ powW 11 true 4, ev a b c v = 1) : False :=
  big_false O (y := powC10_y) (by decide +kernel) (A := powC10) (n := powC10_n) (S := powC10_S) (by decide +kernel) hR

end OrderFive
