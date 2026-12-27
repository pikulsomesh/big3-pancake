import OrderFive.Finite
import OrderFive.Data.T24

/-! The group number 24 of `lovasz/order5/ORDER5.md`, section 11: every quotient has an odd number of points.
Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

noncomputable section

namespace OrderFive

open OrderSix Facts

def R24 : List (List ℕ) := [[1, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 2, 1, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 2], [2, 0, 2, 0, 1, 2, 1, 0, 2, 0, 2, 2, 0, 2, 0, 1, 2, 1, 0, 2, 0, 2], [0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 2, 0, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 2], [2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 2]]

theorem defs24 : all T24.defOk T24.nd 0 = true := by decide +kernel
theorem steps24 : all (T24.stepsOk (base 5 5 ++ R24) [[1], [2]]) ((T24.nf - T24.nd + 31) / 32) 0 = true := by decide +kernel
theorem rows24 : all T24.rowsOk ((3 * T24.N + 31) / 32) 0 = true := by decide +kernel
theorem inv24 : all T24.invOk T24.N 0 = true := by decide +kernel
theorem down24 : all T24.downOk T24.N 0 = true := by decide +kernel

theorem cycle_24 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (O : Ok a b c 5 5)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hR : ∀ w ∈ R24, ev a b c w = 1) : HC a b c :=
  cycle_of_points ⟨⟨all_of defs24, all_of steps24⟩, by decide +kernel, all_of rows24, all_of inv24⟩
    (by decide +kernel) (all_of down24) (by decide +kernel) O hgen hR

end OrderFive
