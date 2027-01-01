import ReflOddAll.Main

/-! The reflection case for an odd index `|bc|/|K₀| ≥ 18126`. -/

namespace ReflOddAll

universe u

/-- **An odd index.** The theorem `ReflSharp.hamilton_cycle_of_reflection_odd` with the bound 18126: `D ∩ aDa`
contains a reflection `r`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and `|bc|/|K₀|` is odd. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm : 18126 ≤ orderOf (b * c) / Nat.card K₀)
    (ho : Odd (orderOf (b * c) / Nat.card K₀)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_bound ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (by omega) ?_
  have := ReflMap.odd_primes ho hm
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

end ReflOddAll
