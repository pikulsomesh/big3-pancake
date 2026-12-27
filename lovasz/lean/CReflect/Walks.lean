import CReflect.Forest

/-! Walks that close up in a normal subgroup `⟨(bc)ⁿ⟩` of any order and leave an odd number of
cycles. -/

namespace CReflect

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Finset

universe u

variable {G : Type u} [Group G] {a b c : G} {n r : ℕ} {x : ℕ → G}

open Classical in
/-- **Walks that leave an odd number of cycles.** The walk visits `r` different points, `4 ≤ r ≤ d/12`, where `d` is
the number of neighbours of a point, it ends in the normal subgroup `⟨(bc)ⁿ⟩` of any
order, the number of cycles that it leaves at its points is odd, and `r` is even or both letters
occur. Then there is a Hamilton cycle. -/
theorem hamilton_of_core_walk [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Closes a b c n r x) {κ : ℤ} (hw : walk a x r = ((b * c) ^ n) ^ κ)
    (hodd : Odd (left b c n r x κ))
    (hletters : Even r ∨ (∃ i < r, x i = b) ∧ ∃ i < r, x i = c)
    (hr4 : 4 ≤ r) (hd : 12 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have haD : a ∉ Subgroup.closure {b, c} := notMem_of_degree (by omega)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, haD⟩
  have hcard := W.coreWalk.card_points
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨S, hS, hScard⟩ := theoremH H hv (Z := walkPoints a (Subgroup.closure {b, c}) r x)
      (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
    rw [hcard] at hScard
    have := ncard_nbrs_le (a := a) (D := Subgroup.closure {b, c})
    exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 haD W hw hodd (by omega) (by omega) hS hScard
  obtain ⟨hxb, hxc⟩ := hletters.resolve_left (Nat.not_even_iff_odd.2 hr)
  have hdis : Disjoint (pointsOf a b c r x b) (pointsOf a b c r x c) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, hi, h1, h2⟩ := mem_pointsOf.1 hp
    obtain ⟨j, hj, h1', h2'⟩ := mem_pointsOf.1 hp'
    have := W.coreWalk.distinct' hbD hcD i j hi hj (h2.symm.trans h2')
    subst this
    exact hbc (h1.symm.trans h1')
  have hunion : pointsOf a b c r x b ∪ pointsOf a b c r x c =
      walkPoints a (Subgroup.closure {b, c}) r x := by
    ext p
    rw [mem_union, mem_pointsOf, mem_pointsOf, mem_walkPoints]
    constructor
    · have key : ∀ i < r, ∃ j < r, ((walk a x (i + 1) : G) : G ⧸ Subgroup.closure {b, c}) =
          (walk a x j : G) := by
        intro i hi
        by_cases h : i + 1 = r
        · exact ⟨0, by omega, by rw [h, W.coreWalk.point_last hbD hcD]⟩
        · exact ⟨i + 1, by omega, rfl⟩
      rintro (⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩) <;> exact key i hi
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, h⟩ : ∃ j < r, ((walk a x i : G) : G ⧸ Subgroup.closure {b, c}) =
          (walk a x (j + 1) : G) := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact ⟨r - 1, by omega, by
            rw [Nat.sub_add_cancel (by omega), W.coreWalk.point_last hbD hcD]⟩
        · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h0]⟩
      rcases W.letters j with h1 | h1
      exacts [Or.inl ⟨j, hj, h1, h⟩, Or.inr ⟨j, hj, h1, h⟩]
  have hc1 : (pointsOf a b c r x b ∪ pointsOf a b c r x c).card = r := by rw [hunion, hcard]
  have hc2 := hc1
  rw [card_union_of_disjoint hdis] at hc2
  have hb0 : (pointsOf a b c r x b).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxb; exact ⟨_, mem_pointsOf.2 ⟨i, hi, h, rfl⟩⟩
  have hc0 : (pointsOf a b c r x c).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxc; exact ⟨_, mem_pointsOf.2 ⟨i, hi, h, rfl⟩⟩
  obtain ⟨S, hS, hfree, hScard⟩ : ∃ S : Finset G,
      JoinsTwo a b (pointsOf a b c r x b : Set (G ⧸ Subgroup.closure {b, c}))
        (pointsOf a b c r x c) S ∧
      (∀ g ∈ S, ((tri a b (Subgroup.closure {b, c}) g).filter fun p =>
        p ∈ pointsOf a b c r x b ∪ pointsOf a b c r x c).card ≤ 1) ∧
      2 * S.card + r = Nat.card (G ⧸ Subgroup.closure {b, c}) + 1 := by
    by_cases h : 3 ≤ (pointsOf a b c r x b).card
    · obtain ⟨S, h1, h2, h4⟩ := contraction_two H hv hdis hc0 h (by rwa [hc1]) (by rwa [hc1])
      exact ⟨S, h1, h2, by omega⟩
    · obtain ⟨m, hm⟩ := id hr
      obtain ⟨S, h1, h2, h4⟩ := contraction_two H hv hdis.symm hb0 (by omega)
        (by rwa [union_comm, hc1]) (by rwa [union_comm, hc1])
      exact ⟨S, h1.symm, by rwa [union_comm], by omega⟩
  rw [hunion] at hfree
  exact hamilton_of_forest_two ha hb hc hab hac hbc hgen h3 haD W hw hodd hxb hxc hS hfree hScard

/-- **Even walks that leave an odd number of cycles.** If `r` is even, `d ≥ 40` and `2 ≤ r ≤ d/2`, there is a
Hamilton cycle. -/
theorem hamilton_of_even_core_walk [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Closes a b c n r x) {κ : ℤ} (hw : walk a x r = ((b * c) ^ n) ^ κ)
    (hodd : Odd (left b c n r x κ)) (hr : Even r) (hr2 : 2 ≤ r)
    (hd : 40 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (hrd : 2 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have haD : a ∉ Subgroup.closure {b, c} := notMem_of_degree (by omega)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hcard := W.coreWalk.card_points
  obtain ⟨S, hS, hScard⟩ := FaceAny.forest H (Z := walkPoints a (Subgroup.closure {b, c}) r x)
    hd hv (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
  rw [hcard] at hScard
  have := ncard_nbrs_le (a := a) (D := Subgroup.closure {b, c})
  exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 haD W hw hodd (by omega) (by omega) hS hScard

end CReflect
