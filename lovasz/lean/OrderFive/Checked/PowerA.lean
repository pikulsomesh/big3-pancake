import OrderFive.Data.PowerA
import OrderFive.Power
import OrderFive.Checked.G2
import OrderFive.Checked.G5

/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

theorem place0 (hR : ∀ v ∈ invRel (places.getD 0 []), ev a b c v = 1) : ev a b c (R2.getD 0 []) = 1 :=
  big_elem O (A := powA0) (n := powA0_n) (S := powA0_S) (by decide +kernel) hR

theorem place1 (hR : ∀ v ∈ invRel (places.getD 1 []), ev a b c v = 1) : ev a b c (R2.getD 0 []) = 1 :=
  big_elem O (A := powA1) (n := powA1_n) (S := powA1_S) (by decide +kernel) hR

theorem place2 (hR : ∀ v ∈ invRel (places.getD 2 []), ev a b c v = 1) : ev a b c (R2.getD 0 []) = 1 :=
  big_elem O (A := powA2) (n := powA2_n) (S := powA2_S) (by decide +kernel) hR

theorem place3 (hR : ∀ v ∈ invRel (places.getD 3 []), ev a b c v = 1) : ev a b c (R2.getD 0 []) = 1 :=
  big_elem O (A := powA3) (n := powA3_n) (S := powA3_S) (by decide +kernel) hR

theorem place4 (hR : ∀ v ∈ invRel (places.getD 4 []), ev a b c v = 1) : ev a b c (R2.getD 0 []) = 1 :=
  big_elem O (A := powA4) (n := powA4_n) (S := powA4_S) (by decide +kernel) hR

theorem place5 (hR : ∀ v ∈ invRel (places.getD 5 []), ev a b c v = 1) : ev a b c (R2.getD 0 []) = 1 :=
  big_elem O (A := powA5) (n := powA5_n) (S := powA5_S) (by decide +kernel) hR

theorem place6 (hR : ∀ v ∈ invRel (places.getD 6 []), ev a b c v = 1) : ev a b c (R5.getD 0 []) = 1 :=
  big_elem O (A := powA6) (n := powA6_n) (S := powA6_S) (by decide +kernel) hR

theorem place7 (hR : ∀ v ∈ invRel (places.getD 7 []), ev a b c v = 1) : ev a b c (R5.getD 0 []) = 1 :=
  big_elem O (A := powA7) (n := powA7_n) (S := powA7_S) (by decide +kernel) hR

theorem place8 (hR : ∀ v ∈ invRel (places.getD 8 []), ev a b c v = 1) : ev a b c (R5.getD 0 []) = 1 :=
  big_elem O (A := powA8) (n := powA8_n) (S := powA8_S) (by decide +kernel) hR

theorem place9 (hR : ∀ v ∈ invRel (places.getD 9 []), ev a b c v = 1) : ev a b c (R5.getD 0 []) = 1 :=
  big_elem O (A := powA9) (n := powA9_n) (S := powA9_S) (by decide +kernel) hR

end OrderFive
