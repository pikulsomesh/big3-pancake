import OrderFive.Data.PowerE
import OrderFive.Power
import OrderFive.Far

/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

theorem q1 (hR : ∀ v ∈ invRel (places.getD 14 []), ev a b c v = 1) : ev a b c (q1W) = 1 :=
  big_elem O (A := powE0) (n := powE0_n) (S := powE0_S) (by decide +kernel) hR

theorem q2 (hR : ∀ v ∈ invRel (places.getD 14 []), ev a b c v = 1) : ev a b c (q2W) = 1 :=
  big_elem O (A := powE1) (n := powE1_n) (S := powE1_S) (by decide +kernel) hR

theorem far0_0 (hR : ∀ v ∈ relW 0 0, ev a b c v = 1) : False :=
  big_false O (y := powE2_y) (by decide +kernel) (A := powE2) (n := powE2_n) (S := powE2_S) (by decide +kernel) hR

theorem far0_1 (hR : ∀ v ∈ relW 0 1, ev a b c v = 1) : False :=
  big_false O (y := powE3_y) (by decide +kernel) (A := powE3) (n := powE3_n) (S := powE3_S) (by decide +kernel) hR

theorem far0_2 (hR : ∀ v ∈ relW 0 2, ev a b c v = 1) : False :=
  big_false O (y := powE4_y) (by decide +kernel) (A := powE4) (n := powE4_n) (S := powE4_S) (by decide +kernel) hR

theorem far0_3 (hR : ∀ v ∈ relW 0 3, ev a b c v = 1) : False :=
  big_false O (y := powE5_y) (by decide +kernel) (A := powE5) (n := powE5_n) (S := powE5_S) (by decide +kernel) hR

theorem far0_4 (hR : ∀ v ∈ relW 0 4, ev a b c v = 1) : False :=
  big_false O (y := powE6_y) (by decide +kernel) (A := powE6) (n := powE6_n) (S := powE6_S) (by decide +kernel) hR

theorem far0_5 (hR : ∀ v ∈ relW 0 5, ev a b c v = 1) : False :=
  big_false O (y := powE7_y) (by decide +kernel) (A := powE7) (n := powE7_n) (S := powE7_S) (by decide +kernel) hR

theorem far0_6 (hR : ∀ v ∈ relW 0 6, ev a b c v = 1) : False :=
  big_false O (y := powE8_y) (by decide +kernel) (A := powE8) (n := powE8_n) (S := powE8_S) (by decide +kernel) hR

theorem far0_7 (hR : ∀ v ∈ relW 0 7, ev a b c v = 1) : False :=
  big_false O (y := powE9_y) (by decide +kernel) (A := powE9) (n := powE9_n) (S := powE9_S) (by decide +kernel) hR

theorem far0_8 (hR : ∀ v ∈ relW 0 8, ev a b c v = 1) : False :=
  big_false O (y := powE10_y) (by decide +kernel) (A := powE10) (n := powE10_n) (S := powE10_S) (by decide +kernel) hR

theorem far0_9 (hR : ∀ v ∈ relW 0 9, ev a b c v = 1) : False :=
  big_false O (y := powE11_y) (by decide +kernel) (A := powE11) (n := powE11_n) (S := powE11_S) (by decide +kernel) hR

end OrderFive
