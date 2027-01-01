import ReflCellsSmall.QBd
import ReflCells.Count

/-! There is no normal form, so there is a tree of lines on the bags: points in 5 or 7 cells. -/

namespace ReflCellsSmall.Q

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

section
variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- **The count.** -/
theorem Cy.contra (H : Cy g 𝓚 bag C M π 𝓒) (hg : g = 5 ∨ g = 7)
    (hc : Fintype.card V + 3 + ∑ B ∈ 𝓒, wt B.card ≤ 2 * Fintype.card Q) : False := by
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by have := H.bg.C2; omega : 0 < C.card)
  set Bg := univ.filter fun Y => Big bag C π Y with hBg
  set S := univ.filter fun Y => ¬ Big bag C π Y with hS
  have e0 : Bg.card + S.card = Fintype.card Q := by
    rw [hBg, hS, card_filter_add_card_filter_not, card_univ]
  have e1 : Fintype.card V = ∑ Y ∈ Bg, cc π Y + S.card := by
    have h1 : Fintype.card V = ∑ Y, cc π Y := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      rfl
    rw [h1, ← sum_filter_add_sum_filter_not univ fun Y => Big bag C π Y]
    congr 1
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun Y hY => (H.small (mem_filter.1 hY).2).1
  have e2 : ∑ B ∈ 𝓒, lag 𝓚 bag C π B = 2 * g * S.card := by
    have h1 : ∀ B ∈ 𝓒, lag 𝓚 bag C π B = ∑ X ∈ S, (3 - (pts bag π X).card) * Flg 𝓚 bag π X B := by
      intro B hB
      refine sum_subset (fun X hX => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩) fun X hX hX' => ?_
      have hX := (mem_filter.1 hX).2
      have h2 : Flg 𝓚 bag π X B = 0 := by
        refine sum_eq_zero fun κ hκ => card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun p hp => hX' ?_)
        obtain ⟨h3, h4⟩ := mem_inter.1 hp
        rw [← mem_pts.1 h4]
        rw [← mem_pts.1 h4] at hX
        exact mem_filter.2 ⟨(mem_filter.1 hκ).2.2 p h3, hX⟩
      rw [h2, mul_zero]
    rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun X hX => ?_
    have hX := (mem_filter.1 hX).2
    have h3 : ∑ B ∈ 𝓒, Flg 𝓚 bag π X B = g * (pts bag π X).card := by
      rw [← H.tet.sum_card]
      unfold Flg
      rw [← sum_biUnion]
      · refine sum_subset (fun κ hκ => ?_) fun κ hκ hκ' => ?_
        · obtain ⟨B, -, h⟩ := mem_biUnion.1 hκ; exact (mem_filter.1 h).1
        · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun p hp => hκ' ?_)
          obtain ⟨h3, h4⟩ := mem_inter.1 hp
          have h5 := H.cross hX hκ h3 (mem_pts.1 h4)
          obtain ⟨B, hB, h6⟩ := H.block hκ h5
          exact mem_biUnion.2 ⟨B, hB, mem_filter.2 ⟨hκ, h5, h6⟩⟩
      · intro B hB B' hB' hne
        rw [Function.onFun, disjoint_left]
        intro κ h h'
        obtain ⟨-, h2, h3⟩ := mem_filter.1 h
        obtain ⟨-, -, h4⟩ := mem_filter.1 h'
        exact hne (H.uniq h2 (mem_coe.1 hB) (mem_coe.1 hB') h3 h4)
    rw [← mul_sum, h3]
    have h4 := (H.small_pts hX).1
    have h5 := H.pts_pos X
    rcases (by omega : (pts bag π X).card = 1 ∨ (pts bag π X).card = 2) with h | h <;> rw [h] <;> omega
  have e3 : ∀ B ∈ 𝓒, lag 𝓚 bag C π B ≤ 2 * g * wt B.card + ∑ Y ∈ Bg,
      if B.filter (fun X => Big bag C π X) = {Y} then ls g 𝓚 bag C π B else 0 := by
    intro B hB
    rcases Nat.lt_trichotomy (B.filter fun X => Big bag C π X).card 1 with h | h | h
    · exact (H.none hB (card_eq_zero.1 (by omega))).trans (Nat.le_add_right _ _)
    · obtain ⟨Y, hY⟩ := card_eq_one.1 h
      have h1 : Y ∈ Bg := mem_filter.2 ⟨mem_univ _, (H.DDB (mem_DD.2 ⟨hB, hY⟩)).2.2.1⟩
      have h2 := single_le_sum (f := fun Y => if B.filter (fun X => Big bag C π X) = {Y} then
        ls g 𝓚 bag C π B else 0) (fun _ _ => Nat.zero_le _) h1
      simp only [ite_eq_left hY] at h2
      unfold ls at h2 ⊢
      omega
    · exact (H.many h).trans (Nat.le_add_right _ _)
  have e4 := sum_le_sum e3
  rw [e2, sum_add_distrib, ← mul_sum, sum_comm] at e4
  have e5 : ∀ Y ∈ Bg, (∑ B ∈ 𝓒, if B.filter (fun X => Big bag C π X) = {Y} then ls g 𝓚 bag C π B else 0) + 4 * g ≤
      2 * g * cc π Y + if Y = π (bag c₀) then 6 * g - 1 else 0 := by
    intro Y hY
    rw [← sum_filter]
    by_cases h : ∃ c ∈ C, π (bag c) = Y
    · have h1 : Y = π (bag c₀) := by
        obtain ⟨c, hc, rfl⟩ := h
        rw [(H.bg.Cb c hc c₀).2 hc₀]
      rw [ite_eq_left h1]
      have h2 := H.payC h
      change ∑ B ∈ DD bag C π 𝓒 Y, ls g 𝓚 bag C π B + 4 * g ≤ _
      omega
    · exact (H.payA h hg (mem_filter.1 hY).2).trans (Nat.le_add_right _ _)
  have e6 := sum_le_sum e5
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at e6
  have e7 : ∑ Y ∈ Bg, (if Y = π (bag c₀) then 6 * g - 1 else 0) ≤ 6 * g - 1 := by
    rw [sum_ite_eq']; split_ifs <;> omega
  rcases hg with rfl | rfl <;> omega

end

/-! ### Lines -/

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {g : ℕ} {tr : T → Finset P} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P}

/-- **The tree**, for an odd number of bags: the lines are the triples of points in the cells. -/
theorem exists_forest_g (hg : g = 5 ∨ g = 7) (h3 : ∀ t, (tr t).card = 3) (H : Tg g 𝓚)
    (htr : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, p ≠ q → p ≠ r → q ≠ r → ∃ t, p ∈ tr t ∧ q ∈ tr t ∧ r ∈ tr t)
    (K : Bh g 𝓚 bag C M) (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (ReflMap.TU tr bag), IsForest (ReflMap.ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V := by
  refine (forest_or_normal Graphic.graphicParity (ReflMap.ta tr bag) (ReflMap.ta_card h3) hV).resolve_right fun ⟨N⟩ => ?_
  obtain ⟨𝓒, L, hc⟩ := ReflCubic.exists_lin h3 N
  refine Cy.contra (g := g) (𝓚 := 𝓚) (bag := bag) (C := C) (M := M) (π := N.π) (𝓒 := 𝓒)
    ⟨by omega, H, K, N.surj, L.two_le, L.pair, L.inter, ?_⟩ hg hc
  intro κ hκ p hp q hq r hr hne B hB h1 h2
  by_cases e1 : N.π (bag p) = N.π (bag r)
  · rw [← e1]; exact h1
  by_cases e2 : N.π (bag q) = N.π (bag r)
  · rw [← e2]; exact h2
  obtain ⟨t, t1, t2, t3⟩ := htr κ hκ p hp q hq r hr (fun h => hne (by rw [h])) (fun h => e1 (by rw [h]))
    fun h => e2 (by rw [h])
  exact L.line t p t1 q t2 r t3 hne e1 B hB h1 h2

end ReflCellsSmall.Q
