import ReflMini.Main
import ReflTiny.Even

/-! The reflection case for an odd index `|bc|/|K₀|`: prime powers from 23 on, and all odd numbers from 47 on. -/

namespace ReflMini

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The numbers for an odd index, if there are at most two common neighbours. -/
lemma num_two {m l : ℕ} (hm : 2 ≤ m) (hl : l ≤ 2) (he : Even l) (l0 : 0 < l) : ReflTiny.Num m l := by
  obtain rfl : l = 2 := by obtain ⟨k, hk⟩ := he; omega
  refine ⟨by omega, fun x hx _ => ?_⟩
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
  nlinarith

/-- **An odd index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `m' = |bc|/|K₀|` is odd. If `m' ≥ 47`, or if `m' ≥ 23` is a prime power, then the Cayley graph has a
Hamilton cycle. -/
theorem hamilton_cycle_of_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hm : 47 ≤ orderOf (b * c) / Nat.card K₀ ∨
      23 ≤ orderOf (b * c) / Nat.card K₀ ∧ (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases hm with hm | ⟨hm, hw⟩
  · exact ReflTiny.hamilton_cycle_of_odd_large ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho hm
  by_cases h41 : 41 ≤ orderOf (b * c) / Nat.card K₀
  · exact ReflTiny.hamilton_cycle_of_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho h41 (Or.inl hw)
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
  have h2w : 2 ^ (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 2 :=
    (Nat.pow_le_pow_right two_pos hw).trans (by norm_num)
  have hL := ReflLift.col_odd H₀ za zb zc E (by rwa [hord])
  refine hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    ((ReflLift.col_map hπ₀ hKD).1 hL) (by rw [hord]; exact ⟨h2w, by obtain ⟨o, ho⟩ := ho; omega, by omega⟩) fun _ h6 => ?_
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h7 := ReflTiny.many_points H₀ I₀ za zb zc E hL (by rwa [hord]) fun l h1 h2 _ h3 => by
    rw [hord] at h1 ⊢; exact num_two (by omega) (h1.trans h2w) h2 h3
  rw [hord, ← Nat.card_congr φ] at h7
  obtain ⟨o, ho⟩ := ho
  omega

end ReflMini
