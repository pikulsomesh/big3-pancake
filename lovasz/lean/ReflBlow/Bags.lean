import ReflBlow.Tree
import ReflMap.Lines

/-! The tree of hexagons for bags of points: outside a set `X₀` every bag has one or two points. Only the
numbers `|X₀|` and the number of bags with two points count. -/

namespace ReflBlow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open EvenRefl (Fl nbrs_card2)
open EvenFull (two_lines geoL)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- **The tree on bags.** -/
theorem tree_bags [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
    (E : Reflection.Fl a b c D χ r n) (hD : Nat.card D = 2 * orderOf (c * b)) {X₀ : Finset (G ⧸ D)}
    {V : Type u} [Fintype V] {bag : G ⧸ D → V} (surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x)
    (two : ∀ x, (bp X₀ bag x).card ≤ 2) {e : ℕ} (he : (univ.filter fun x => (bp X₀ bag x).card = 2).card ≤ e)
    (hm : 160 ≤ orderOf (c * b)) (hX : 16 * X₀.card ≤ orderOf (c * b)) (he8 : 8 * e ≤ orderOf (c * b))
    (hn : 4 * (2 * X₀.card + e + 1) ≤ orderOf (c * b)) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset {t : Hx a b // Usable (trh a b D) X₀ bag t},
      IsForest (fun t : {t : Hx a b // Usable (trh a b D) X₀ bag t} => (trh a b D t.1).image bag) S ∧
      2 * S.card + 1 = Fintype.card V := by
  have E' : Fl a b c D χ r n := ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  have c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ e := by
    refine le_trans (le_of_eq ?_) he
    rw [card_filter]
    refine sum_congr rfl fun x _ => ?_
    have := two x
    split_ifs <;> omega
  have near : ∀ p, p ∉ X₀ → (univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ 2 * X₀.card + e + 1 := by
    intro p hp
    let Ux := X₀.biUnion fun q => univ.filter fun t : Hx a b => p ≠ q ∧ (p ∈ trh a b D t ∧ q ∈ trh a b D t)
    let F := univ.filter fun x => (bp X₀ bag x).card = 2
    let Ur := F.biUnion fun x => univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ bp X₀ bag x ⊆ trh a b D t
    have h : (univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t) ⊆ Ux ∪ Ur := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      by_cases h3 : ∃ q ∈ trh a b D t, q ∈ X₀
      · obtain ⟨q, h3, h4⟩ := h3
        exact mem_union_left _ (mem_biUnion.2 ⟨q, h4, mem_filter.2 ⟨mem_univ _,
          fun h => hp (by rw [h]; exact h4), h1, h3⟩⟩)
      push Not at h3
      obtain ⟨q, hq, q', hq', hqq, hne⟩ : ∃ q ∈ trh a b D t, ∃ q' ∈ trh a b D t,
          bag q = bag q' ∧ q ≠ q' := by
        by_contra hcon
        push Not at hcon
        exact h2 ⟨h3, hcon⟩
      have h4 : ({q, q'} : Finset (G ⧸ D)) ⊆ bp X₀ bag (bag q) := fun z hz => by
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [mem_bp.2 ⟨h3 _ hq, rfl⟩, mem_bp.2 ⟨h3 _ hq', hqq.symm⟩]
      have h5 := card_le_card h4
      rw [card_pair hne] at h5
      have h6 := eq_of_subset_of_card_le h4 (by rw [card_pair hne]; exact two _)
      refine mem_union_right _ (mem_biUnion.2 ⟨bag q, mem_filter.2 ⟨mem_univ _, le_antisymm (two _) h5⟩,
        mem_filter.2 ⟨mem_univ _, h1, fun z hz => ?_⟩⟩)
      rw [← h6, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have cUx : Ux.card ≤ X₀.card * 2 := card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q _ => by
      by_cases h : p = q
      · simp [h]
      · refine (card_le_card fun t ht => ?_).trans (two_lines H E' h)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩)
    have cUr : Ur.card ≤ F.card + 1 := by
      have h1 : ∀ x ∈ F, (univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ bp X₀ bag x ⊆ trh a b D t).card ≤
          1 + if x = bag p then 1 else 0 := by
        intro x hx
        obtain ⟨q, q', hne, hq⟩ := card_eq_two.1 (mem_filter.1 hx).2
        have mq : ∀ {t : Hx a b}, bp X₀ bag x ⊆ trh a b D t → q ∈ trh a b D t ∧ q' ∈ trh a b D t :=
          fun h => ⟨h (by rw [hq]; simp), h (by rw [hq]; simp)⟩
        by_cases hxp : x = bag p
        · rw [ite_eq_left hxp]
          refine (card_le_card fun t ht => ?_).trans (two_lines H E' hne)
          exact mem_filter.2 ⟨mem_univ _, mq (mem_filter.1 ht).2.2⟩
        · rw [ite_eq_right hxp, card_le_one]
          intro t ht t' ht'
          obtain ⟨-, t1, t2⟩ := mem_filter.1 ht
          obtain ⟨-, t1', t2'⟩ := mem_filter.1 ht'
          have hb : ∀ z ∈ bp X₀ bag x, p ≠ z := fun z hz h => hxp (by rw [h]; exact (mem_bp.1 hz).2.symm)
          exact ReflMap.line_ne H xb xc E (hb q (by rw [hq]; simp)) (hb q' (by rw [hq]; simp)) hne
            t1 (mq t2).1 (mq t2).2 t1' (mq t2').1 (mq t2').2
      refine card_biUnion_le.trans ((sum_le_sum h1).trans ?_)
      rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
      refine Nat.add_le_add_left ((card_le_card (t := {bag p}) fun x hx => ?_).trans (card_singleton _).le) _
      rw [(mem_filter.1 hx).2]; exact mem_singleton_self _
    have h3 := (card_le_card h).trans (card_union_le _ _)
    change F.card ≤ e at he
    omega
  have hPc : orderOf (c * b) ≤ Fintype.card (G ⧸ D) := by
    rw [← nbrs_card2 H E' hD, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have B := sys_mk (geoL H xb xc E') (deg_hx H xb xc) hPc (cut_third H E' hD) hm hn he8 hX surj two near c2
  rcases forest_or_normal Graphic.graphicParity
    (fun t : {t : Hx a b // Usable (trh a b D) X₀ bag t} => (trh a b D t.1).image bag) B.card3 hodd with
    ⟨S, s1, s2⟩ | ⟨⟨N⟩⟩
  · exact ⟨S, s1, s2⟩
  · exact (no_normal B N).elim

end ReflBlow
