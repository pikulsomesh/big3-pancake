import OrderFiveNine.Side95

/-! `(ab)³ = 1`, `|ac| = 5`, `|bc| = 9` and `⟨b, c⟩ ∩ a⟨b, c⟩a = 1`: a Hamilton cycle. First version: unless one of seven words is a
power of `abac`. -/

namespace OrderFiveNine

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC)

theorem main59 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 5) (hm : orderOf (b * c) = 9)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    HC a b c ∨ ∃ r ∈ left95, Holds words95 b a c r := by
  classical
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  have c1 := card_dihedral I
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [c1] at h1
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  swap
  · refine Or.inl (hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_)
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]; exact hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have O : OkS a b c 5 9 := okS_of ⟨I, h3, hl, hm, hfree⟩ (Or.inl ⟨rfl, rfl⟩) X free59
  by_contra hne
  obtain ⟨hn1, hn2⟩ := not_or.1 hne
  push Not at hn2
  obtain ⟨L', hgen'⟩ := loop_swap O L hgen
  have hbip' := hbip
  rw [show ({a, b, c} : Set G) = {b, a, c} from Set.insert_comm a b {c}] at hbip'
  exact hn1 (hc_swap (side95 O.swap L' hgen' hbip' hn2))

end OrderFiveNine

#print axioms OrderFiveNine.main59
