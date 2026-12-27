import OrderFive.Data.PowerD
import OrderFive.Power

/-! Large tables for the words of the loop that are left over. Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

theorem xt12 (hR : ∀ v ∈ invRel (places.getD 12 []), ev a b c v = 1) : ev a b c (xtW) = 1 :=
  big_elem O (A := powD0) (n := powD0_n) (S := powD0_S) (by decide +kernel) hR

theorem gp12 (hR : ∀ v ∈ invRel (places.getD 12 []), ev a b c v = 1) : ev a b c (gpW 12) = 1 :=
  big_elem O (A := powD1) (n := powD1_n) (S := powD1_S) (by decide +kernel) hR

theorem fourth12 (hR : ∀ v ∈ rel1 12, ev a b c v = 1) : ev a b c (zW 12 ++ zW 12) ∈ Subgroup.closure {b, c} :=
  big_coset O (A := powD2) (n := powD2_n) (S := powD2_S) (by decide +kernel) hR

theorem second12 (hR : ∀ v ∈ rel2 12, ev a b c v = 1) : ev a b c (zW 12) ∈ Subgroup.closure {b, c} :=
  big_coset O (A := powD3) (n := powD3_n) (S := powD3_S) (by decide +kernel) hR

theorem last12 (hR : ∀ v ∈ rel3 12, ev a b c v = 1) : False :=
  big_false O (y := powD4_y) (by decide +kernel) (A := powD4) (n := powD4_n) (S := powD4_S) (by decide +kernel) hR

theorem xt13 (hR : ∀ v ∈ invRel (places.getD 13 []), ev a b c v = 1) : ev a b c (xtW) = 1 :=
  big_elem O (A := powD5) (n := powD5_n) (S := powD5_S) (by decide +kernel) hR

theorem gp13 (hR : ∀ v ∈ invRel (places.getD 13 []), ev a b c v = 1) : ev a b c (gpW 13) = 1 :=
  big_elem O (A := powD6) (n := powD6_n) (S := powD6_S) (by decide +kernel) hR

theorem fourth13 (hR : ∀ v ∈ rel1 13, ev a b c v = 1) : ev a b c (zW 13 ++ zW 13) ∈ Subgroup.closure {b, c} :=
  big_coset O (A := powD7) (n := powD7_n) (S := powD7_S) (by decide +kernel) hR

theorem second13 (hR : ∀ v ∈ rel2 13, ev a b c v = 1) : ev a b c (zW 13) ∈ Subgroup.closure {b, c} :=
  big_coset O (A := powD8) (n := powD8_n) (S := powD8_S) (by decide +kernel) hR

theorem last13 (hR : ∀ v ∈ rel3 13, ev a b c v = 1) : False :=
  big_false O (y := powD9_y) (by decide +kernel) (A := powD9) (n := powD9_n) (S := powD9_S) (by decide +kernel) hR

end OrderFive
