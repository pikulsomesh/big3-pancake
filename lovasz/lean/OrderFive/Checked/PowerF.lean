import OrderFive.Data.PowerF
import OrderFive.Power
import OrderFive.Far

/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

theorem far1_0 (hR : ∀ v ∈ relW 1 0, ev a b c v = 1) : False :=
  big_false O (y := powF0_y) (by decide +kernel) (A := powF0) (n := powF0_n) (S := powF0_S) (by decide +kernel) hR

theorem far1_1 (hR : ∀ v ∈ relW 1 1, ev a b c v = 1) : False :=
  big_false O (y := powF1_y) (by decide +kernel) (A := powF1) (n := powF1_n) (S := powF1_S) (by decide +kernel) hR

theorem far1_2 (hR : ∀ v ∈ relW 1 2, ev a b c v = 1) : False :=
  big_false O (y := powF2_y) (by decide +kernel) (A := powF2) (n := powF2_n) (S := powF2_S) (by decide +kernel) hR

theorem far1_3 (hR : ∀ v ∈ relW 1 3, ev a b c v = 1) : False :=
  big_false O (y := powF3_y) (by decide +kernel) (A := powF3) (n := powF3_n) (S := powF3_S) (by decide +kernel) hR

theorem far1_4 (hR : ∀ v ∈ relW 1 4, ev a b c v = 1) : False :=
  big_false O (y := powF4_y) (by decide +kernel) (A := powF4) (n := powF4_n) (S := powF4_S) (by decide +kernel) hR

theorem far1_5 (hR : ∀ v ∈ relW 1 5, ev a b c v = 1) : False :=
  big_false O (y := powF5_y) (by decide +kernel) (A := powF5) (n := powF5_n) (S := powF5_S) (by decide +kernel) hR

theorem far1_6 (hR : ∀ v ∈ relW 1 6, ev a b c v = 1) : False :=
  big_false O (y := powF6_y) (by decide +kernel) (A := powF6) (n := powF6_n) (S := powF6_S) (by decide +kernel) hR

theorem far1_7 (hR : ∀ v ∈ relW 1 7, ev a b c v = 1) : False :=
  big_false O (y := powF7_y) (by decide +kernel) (A := powF7) (n := powF7_n) (S := powF7_S) (by decide +kernel) hR

theorem far1_8 (hR : ∀ v ∈ relW 1 8, ev a b c v = 1) : False :=
  big_false O (y := powF8_y) (by decide +kernel) (A := powF8) (n := powF8_n) (S := powF8_S) (by decide +kernel) hR

theorem far1_9 (hR : ∀ v ∈ relW 1 9, ev a b c v = 1) : False :=
  big_false O (y := powF9_y) (by decide +kernel) (A := powF9) (n := powF9_n) (S := powF9_S) (by decide +kernel) hR

end OrderFive
