import ShortChains.Theorem1
import OddOrders.Main

/-! The theorem on closed chains of 3 or 4 hexagons joined with the theorem of `ODD_ORDERS.md`: no
condition on relations is left, only on common neighbours and on the turns of 3-chains. -/

namespace ShortChains

universe u

/-- **Large `|bc|` of either parity** (`SHORT_CHAINS.md`, Corollary). `D ∩ aDa = 1`, two points
never have more than `J` common neighbours, every turn of a closed chain of 3 hexagons is at least
`τ ≥ 1600 J`, and `|bc|` is at least `1600000 J` and at least `20000 (log v / log |bc| + 1)`, where
`v` is the number of cosets of `⟨b, c⟩`. -/
theorem hamilton_cycle_of_common {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    {τ J : ℕ} (hT : Turn a b c (Subgroup.closure {b, c}) τ)
    (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 1600000 * J ≤ orderOf (b * c))
    (hτ : 1600 * J ≤ τ)
    (hl : 20000 * (Real.log (Nat.card (G ⧸ Subgroup.closure {b, c})) / Real.log (orderOf (b * c)) + 1)
      ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hC : NoChain 4 a b (Subgroup.closure {b, c})
  · exact OddOrders.hamilton_cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hC hl
  · exact hamilton_cycle_of_short_chain a b c ha hb hc hab hac hbc hgen h3 hF hC hT hJ hm hτ

end ShortChains
