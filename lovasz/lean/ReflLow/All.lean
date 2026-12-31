import EvenHalf.Main
import ReflLow.Main

/-! `D ∩ aDa` contains a reflection, without a condition on `(rb)²`. -/

namespace ReflLow

/-- **A reflection.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` consists of the rotations in
`D ∩ aDa`, and `|bc|/|K₀| ≥ 7.5·10¹³`: then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_any_reflection {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hm : 75 * 10 ^ 12 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h2 : (r * b) ^ 2 ∈ K₀
  · exact EvenHalf.hamilton_cycle_of_sq_mem ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
      (le_trans (by norm_num) hm)
  · exact hamilton_cycle_of_reflection ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm

end ReflLow
