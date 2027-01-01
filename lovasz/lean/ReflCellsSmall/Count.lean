import ReflCellsSmall.Bound
import ReflCubic.Count
import Graphic.Main

/-! There is no normal form, so there is a tree of lines on the bags. -/

namespace ReflCellsSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

section
variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- **The count.** -/
theorem Cx.contra (H : Cx 𝓚 bag C M π 𝓒) (hc : Fintype.card V + 3 + ∑ B ∈ 𝓒, wt B.card ≤ 2 * Fintype.card Q) :
    False := by
  obtain ⟨f, F⟩ := H.exists_load
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by have := H.bg.C2; omega : 0 < C.card)
  set Bg := univ.filter fun Y => Big bag C π Y with hBg
  set Sm := univ.filter fun Y => ¬ Big bag C π Y with hSm
  have e0 : Bg.card + Sm.card = Fintype.card Q := by
    rw [hBg, hSm, card_filter_add_card_filter_not, card_univ]
  have e1 : Fintype.card V = ∑ Y ∈ Bg, cc π Y + Sm.card := by
    have h1 : Fintype.card V = ∑ Y, cc π Y := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      rfl
    rw [h1, ← sum_filter_add_sum_filter_not univ fun Y => Big bag C π Y]
    congr 1
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun Y hY => (H.small (mem_filter.1 hY).2).1
  have e2 : ∑ B ∈ 𝓒, lam bag C π f B = 2 * Sm.card := by
    have h1 : ∀ B ∈ 𝓒, lam bag C π f B = ∑ X ∈ Sm, f X B := by
      intro B hB
      refine sum_subset (fun X hX => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩) fun X hX hX' => ?_
      have hX := (mem_filter.1 hX).2
      have h2 : X ∉ B := fun h => hX' (mem_filter.2 ⟨h, hX⟩)
      rcases F.cs X hX B hB with h | ⟨-, h⟩ | ⟨-, -, ⟨κ, -, -, k3, p, hp, rfl⟩, -⟩
      exacts [h, absurd h.1 h2, absurd (k3 p hp) h2]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun X hX => F.two X (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
  have e3 : ∀ B ∈ 𝓒, lam bag C π f B ≤ 2 * wt B.card + ∑ Y ∈ Bg,
      if B.filter (fun X => Big bag C π X) = {Y} then lam bag C π f B - 2 * wt B.card else 0 := by
    intro B hB
    rcases Nat.lt_trichotomy (B.filter fun X => Big bag C π X).card 1 with h | h | h
    · exact (H.none F hB (card_eq_zero.1 (by omega))).trans (Nat.le_add_right _ _)
    · obtain ⟨Y, hY⟩ := card_eq_one.1 h
      have h1 : Y ∈ Bg := mem_filter.2 ⟨mem_univ _, (H.parts hY).2.1⟩
      have h2 := single_le_sum (f := fun Y => if B.filter (fun X => Big bag C π X) = {Y} then
        lam bag C π f B - 2 * wt B.card else 0) (fun _ _ => Nat.zero_le _) h1
      simp only [ite_eq_left hY] at h2
      omega
    · exact (H.many F hB h).trans (Nat.le_add_right _ _)
  have e4 := sum_le_sum e3
  rw [e2, sum_add_distrib, ← mul_sum, sum_comm] at e4
  have e5 : ∀ Y ∈ Bg, (∑ B ∈ 𝓒, if B.filter (fun X => Big bag C π X) = {Y} then lam bag C π f B - 2 * wt B.card else 0) + 4 ≤
      2 * cc π Y + if Y = π (bag c₀) then 5 else 0 := by
    intro Y hY
    rw [← sum_filter]
    by_cases h : ∃ c ∈ C, π (bag c) = Y
    · have h1 : Y = π (bag c₀) := by
        obtain ⟨c, hc, rfl⟩ := h
        rw [(H.bg.Cb c hc c₀).2 hc₀]
      rw [ite_eq_left h1]
      exact H.payC F h
    · exact (H.payA F h (mem_filter.1 hY).2).trans (Nat.le_add_right _ _)
  have e6 := sum_le_sum e5
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at e6
  have e7 : ∑ Y ∈ Bg, (if Y = π (bag c₀) then 5 else 0) ≤ 5 := by
    rw [sum_ite_eq']; split_ifs <;> omega
  omega

end

/-! ### Lines -/

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P}

/-- **The tree**, for an odd number of bags: the lines are the triples of points in the cells. -/
theorem exists_forest (h3 : ∀ t, (tr t).card = 3) (H : Tet 𝓚)
    (htr : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, p ≠ q → p ≠ r → q ≠ r → ∃ t, p ∈ tr t ∧ q ∈ tr t ∧ r ∈ tr t)
    (K : Bg 𝓚 bag C M) (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (ReflMap.TU tr bag), IsForest (ReflMap.ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V := by
  refine (forest_or_normal Graphic.graphicParity (ReflMap.ta tr bag) (ReflMap.ta_card h3) hV).resolve_right fun ⟨N⟩ => ?_
  obtain ⟨𝓒, L, hc⟩ := ReflCubic.exists_lin h3 N
  refine Cx.contra (𝓚 := 𝓚) (bag := bag) (C := C) (M := M) (π := N.π) (𝓒 := 𝓒)
    ⟨H, K, N.surj, L.two_le, L.pair, L.inter, ?_⟩ hc
  intro κ hκ p hp q hq r hr hne B hB h1 h2
  by_cases e1 : N.π (bag p) = N.π (bag r)
  · rw [← e1]; exact h1
  by_cases e2 : N.π (bag q) = N.π (bag r)
  · rw [← e2]; exact h2
  obtain ⟨t, t1, t2, t3⟩ := htr κ hκ p hp q hq r hr (fun h => hne (by rw [h])) (fun h => e1 (by rw [h]))
    fun h => e2 (by rw [h])
  exact L.line t p t1 q t2 r t3 hne e1 B hB h1 h2

end ReflCellsSmall
