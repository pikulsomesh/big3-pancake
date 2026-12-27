import OrderFive.Finite
import OrderFive.Data.T11

/-! The group number 11 of `lovasz/order5/ORDER5.md`, section 11: every quotient has an odd number of points.
Written by `certificates/make.sh`. -/

set_option maxRecDepth 100000

noncomputable section

namespace OrderFive

open OrderSix Facts

def R11 : List (List ℕ) := [[0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1]]

theorem defs11 : all T11.defOk T11.nd 0 = true := by decide +kernel
theorem steps11 : all (T11.stepsOk (base 5 5 ++ R11) [[1], [2]]) ((T11.nf - T11.nd + 31) / 32) 0 = true := by decide +kernel
theorem rows11 : all T11.rowsOk ((3 * T11.N + 31) / 32) 0 = true := by decide +kernel
theorem inv11 : all T11.invOk T11.N 0 = true := by decide +kernel
theorem down11 : all T11.downOk T11.N 0 = true := by decide +kernel

theorem cycle_11 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (O : Ok a b c 5 5)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hR : ∀ w ∈ R11, ev a b c w = 1) : HC a b c :=
  cycle_of_points ⟨⟨all_of defs11, all_of steps11⟩, by decide +kernel, all_of rows11, all_of inv11⟩
    (by decide +kernel) (all_of down11) (by decide +kernel) O hgen hR

end OrderFive
