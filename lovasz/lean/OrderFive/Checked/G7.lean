import OrderFive.Finite
import OrderFive.Data.T7

/-! The group number 7 of `lovasz/order5/ORDER5.md`, section 11: every quotient has an odd number of points.
Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

noncomputable section

namespace OrderFive

open OrderSix Facts

def R7 : List (List ℕ) := [[0, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1]]

theorem defs7 : all T7.defOk T7.nd 0 = true := by decide +kernel
theorem steps7 : all (T7.stepsOk (base 5 5 ++ R7) [[1], [2]]) ((T7.nf - T7.nd + 31) / 32) 0 = true := by decide +kernel
theorem rows7 : all T7.rowsOk ((3 * T7.N + 31) / 32) 0 = true := by decide +kernel
theorem inv7 : all T7.invOk T7.N 0 = true := by decide +kernel
theorem down7 : all T7.downOk T7.N 0 = true := by decide +kernel

theorem cycle_7 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (O : Ok a b c 5 5)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hR : ∀ w ∈ R7, ev a b c w = 1) : HC a b c :=
  cycle_of_points ⟨⟨all_of defs7, all_of steps7⟩, by decide +kernel, all_of rows7, all_of inv7⟩
    (by decide +kernel) (all_of down7) (by decide +kernel) O hgen hR

end OrderFive
