import ReflMini.Three

/-! All odd values of `|bc|/|K₀|` that are settled, and the composite ones if there are at most two common neighbours. -/

namespace ReflMini

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **All odd values that are settled.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, and `m' = |bc|/|K₀|` is odd. If `m' ≤ 5`, or `m' ≥ 47`, or if `m' ≥ 23` is a prime power, then the
Cayley graph has a Hamilton cycle. Not settled: 7, 9, 11, 13, 15, 17, 19, 21, 33, 35, 39, 45. -/
theorem hamilton_cycle_of_odd_all {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hm : orderOf (b * c) / Nat.card K₀ ≤ 5 ∨ 47 ≤ orderOf (b * c) / Nat.card K₀ ∨
      23 ≤ orderOf (b * c) / Nat.card K₀ ∧ (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases hm with hm | hm
  · exact hamilton_cycle_of_three_or_five ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by
      obtain ⟨k, hk⟩ := ho; omega)
  · exact hamilton_cycle_of_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho hm

/-- **At most two common neighbours.** The same for every odd `m' ≥ 23`, prime power or not, if two points on a common
hexagon have at most two common neighbours. For `m'` = 33, 35, 39, 45 this is the part that is settled. -/
theorem hamilton_cycle_of_two_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hL : ColCommon a (Subgroup.closure {b, c}) 2) (hm : 23 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h47 : 47 ≤ orderOf (b * c) / Nat.card K₀
  · exact hamilton_cycle_of_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inl h47)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hmany : 3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 4 := fun _ h6 => by
    obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
    have h7 := ReflTiny.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL) (by rwa [hord]) fun l h1 h2 _ h3 => by
      rw [hord]; exact num_two (by omega) h1 h2 h3
    rw [hord, ← Nat.card_congr φ] at h7
    obtain ⟨o, ho⟩ := ho
    omega
  by_cases h41 : 41 ≤ orderOf (b * c) / Nat.card K₀
  · exact ReflTiny.hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL (Or.inl ⟨le_rfl, h41⟩) hmany
  · exact hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL
      ⟨le_rfl, by obtain ⟨o, ho⟩ := ho; omega, by omega⟩ hmany

end ReflMini
