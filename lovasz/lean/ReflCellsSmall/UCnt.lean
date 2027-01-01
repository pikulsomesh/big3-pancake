import ReflCellsSmall.UBd

/-! There is no normal form, so there is a tree of lines on the bags: `g` chains of length `μ ≥ 4` at every point. -/

namespace ReflCellsSmall.U

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

section
variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- **The count.** -/
theorem Ce.contra (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒)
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
  have e2 : ∑ B ∈ 𝓒, lag 𝓚 bag C π B = 2 * m * S.card := by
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
    have h3 : ∑ B ∈ 𝓒, Flg 𝓚 bag π X B = m * (pts bag π X).card := by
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
  have e3 : ∀ B ∈ 𝓒, lag 𝓚 bag C π B ≤ 2 * m * wt B.card + ∑ Y ∈ Bg,
      if B.filter (fun X => Big bag C π X) = {Y} then lz m 𝓚 bag C π B else 0 := by
    intro B hB
    rcases Nat.lt_trichotomy (B.filter fun X => Big bag C π X).card 1 with h | h | h
    · exact (H.none hB (card_eq_zero.1 (by omega))).trans (Nat.le_add_right _ _)
    · obtain ⟨Y, hY⟩ := card_eq_one.1 h
      have h1 : Y ∈ Bg := mem_filter.2 ⟨mem_univ _, (H.DDB (mem_DD.2 ⟨hB, hY⟩)).2.2.1⟩
      have h2 := single_le_sum (f := fun Y => if B.filter (fun X => Big bag C π X) = {Y} then
        lz m 𝓚 bag C π B else 0) (fun _ _ => Nat.zero_le _) h1
      simp only [ite_eq_left hY] at h2
      unfold lz at h2 ⊢
      omega
    · exact (H.many h).trans (Nat.le_add_right _ _)
  have e4 := sum_le_sum e3
  rw [e2, sum_add_distrib, ← mul_sum, sum_comm] at e4
  have c1 : ∃ c ∈ C, π (bag c) = π (bag c₀) := ⟨c₀, hc₀, rfl⟩
  set Y₀ := π (bag c₀) with hY₀
  have uq : ∀ Y, (∃ c ∈ C, π (bag c) = Y) → Y = Y₀ := by
    rintro Y ⟨c, hc, rfl⟩
    rw [hY₀, (H.bg.Cb c hc c₀).2 hc₀]
  have mY₀ : Y₀ ∈ Bg := mem_filter.2 ⟨mem_univ _, Or.inr c1⟩
  have m18 := H.bg.m18
  let L : Q → ℕ := fun Y => ∑ B ∈ DD bag C π 𝓒 Y, lz m 𝓚 bag C π B
  have eL : ∀ Y, (∑ B ∈ 𝓒, if B.filter (fun X => Big bag C π X) = {Y} then lz m 𝓚 bag C π B else 0) = L Y := fun Y => by
    rw [← sum_filter]; rfl
  rw [sum_congr rfl fun Y _ => eL Y, ← add_sum_erase _ _ mY₀] at e4
  rw [← add_sum_erase _ _ mY₀] at e1
  have hcard : (Bg.erase Y₀).card + 1 = Bg.card := card_erase_add_one mY₀
  have mE : ∀ {Y}, Y ∈ Bg.erase Y₀ → Big bag C π Y ∧ ¬ ∃ c ∈ C, π (bag c) = Y := fun {Y} hY => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hY
    exact ⟨(mem_filter.1 h2).2, fun h => h1 (uq Y h)⟩
  have e5 := sum_le_sum fun Y (hY : Y ∈ Bg.erase Y₀) => H.payA (mE hY).2 (mE hY).1
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at e5
  change ∑ Y ∈ Bg.erase Y₀, L Y + _ ≤ _ at e5
  set W := M.filter fun p => π (bag p) ≠ Y₀ ∧ Big bag C π (π (bag p)) with hW
  have sw : ∑ Y ∈ Bg.erase Y₀, ww bag M π Y ≤ W.card := by
    unfold ww
    rw [← card_biUnion]
    · refine card_le_card fun p hp => ?_
      obtain ⟨Y, hY, h⟩ := mem_biUnion.1 hp
      have h1 := mem_pts.1 (mem_inter.1 h).1
      exact mem_filter.2 ⟨(mem_inter.1 h).2, by rw [h1]; exact (mem_erase.1 hY).1, by rw [h1]; exact (mE hY).1⟩
    · intro Y _ Y' _ hne
      rw [Function.onFun, disjoint_left]
      intro p h h'
      exact hne ((mem_pts.1 (mem_inter.1 h).1).symm.trans (mem_pts.1 (mem_inter.1 h').1))
  have few := H.bg.few
  have tq := H.bg.tq
  have wM : W.card ≤ M.card := card_le_card (filter_subset _ _)
  have pay : L Y₀ + ∑ Y ∈ Bg.erase Y₀, Ex (ww bag M π Y) + 1 ≤ 2 * m * cc π Y₀ + 2 * m := by
    by_cases h0 : ∀ Y ∈ Bg.erase Y₀, Ex (ww bag M π Y) = 0
    · rw [sum_eq_zero h0]; exact H.payC c1
    push Not at h0
    obtain ⟨Y₁, h1, h2⟩ := h0
    have h3 : 4 ≤ ww bag M π Y₁ := by
      by_contra h
      exact h2 (by unfold Ex; split_ifs <;> omega)
    have h6 : ww bag M π Y₁ ≤ (pts bag π Y₁).card := card_le_card inter_subset_left
    have hWM : ∀ p ∈ W, p ∈ M ∧ π (bag p) ≠ Y₀ ∧ Big bag C π (π (bag p)) := fun p hp => mem_filter.1 hp
    have h7 := H.payC2 c1 (mem_erase.1 h1).1 (mE h1).1 (by omega) hWM (H.SW c1 hWM)
    have h7' := fun (h : M.card ≤ W.card) (hM : M.card = 12) => H.payC2 c1 (mem_erase.1 h1).1 (mE h1).1 (by omega) hWM (H.SM c1 (W := W)
      (eq_of_subset_of_card_le (filter_subset _ _ : W ⊆ M) h).ge hM)
    change L Y₀ + _ ≤ _ at h7
    change M.card ≤ W.card → M.card = 12 → L Y₀ + _ ≤ _ at h7'
    have h8 := fun Y (hY : Y ∈ Bg.erase Y₀) => show (3 * Ex (ww bag M π Y) ≤ 5 * ww bag M π Y ∧ 5 ∣ Ex (ww bag M π Y)) ∧ 2 ∣ ww bag M π Y by
      have h9 := single_le_sum (f := fun Y => ww bag M π Y) (fun _ _ => Nat.zero_le _) hY
      change ww bag M π Y ≤ _ at h9
      have h10 := (H.sizes Y).1
      rw [ite_eq_right (mE hY).2] at h10
      exact ⟨Ex_le (by omega) ⟨cc π Y - uu bag C M π Y, by omega⟩, cc π Y - uu bag C M π Y, by omega⟩
    have h10 := sum_le_sum fun Y hY => (h8 Y hY).1.1
    have h11 := dvd_sum fun Y hY => (h8 Y hY).1.2
    have h12 := dvd_sum fun Y hY => (h8 Y hY).2
    rw [← mul_sum, ← mul_sum] at h10
    obtain ⟨v, hv⟩ := h11
    obtain ⟨w, hw⟩ := h12
    rw [hv] at h10 ⊢
    rw [hw] at h10 sw
    have v4 : v ≤ 4 := by omega
    by_cases hM : M.card = 12 ∧ M.card ≤ W.card
    · have := h7' hM.2 hM.1
      omega
    · clear h7'
      have : W.card ≤ 11 := by omega
      interval_cases v <;> omega
  have e9 : 2 * m * Fintype.card Q = 2 * m * Bg.card + 2 * m * S.card := by rw [← e0]; ring
  have e10 := Nat.mul_le_mul_left (2 * m) hc
  rw [e1] at e10
  have e11 : 2 * m * (cc π Y₀ + ∑ Y ∈ Bg.erase Y₀, cc π Y + S.card + 3 + ∑ B ∈ 𝓒, wt B.card) =
    2 * m * cc π Y₀ + 2 * m * ∑ Y ∈ Bg.erase Y₀, cc π Y + 2 * m * S.card + 6 * m + 2 * m * ∑ B ∈ 𝓒, wt B.card := by ring
  have e12 : 2 * m * (2 * Fintype.card Q) = 2 * (2 * m * Bg.card) + 2 * (2 * m * S.card) := by rw [← e0]; ring
  have e13 : 2 * m * Bg.card = 2 * m * (Bg.erase Y₀).card + 2 * m := by rw [← hcard]; ring
  have e14 : (Bg.erase Y₀).card * (4 * m) = 2 * (2 * m * (Bg.erase Y₀).card) := by ring
  rw [e11, e12] at e10
  rw [e14] at e5
  change _ ≤ _ + (L Y₀ + ∑ Y ∈ Bg.erase Y₀, L Y) at e4
  omega

end

/-! ### Lines -/

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {g μ m κ₀ : ℕ} {tr : T → Finset P} {bag : P → V} {C M : Finset P}

/-- **The tree**, for an odd number of bags. -/
theorem exists_forest_l (h3 : ∀ t, (tr t).card = 3) (H : Te g μ m (univ.image tr)) (K : Be g μ m κ₀ (univ.image tr) bag C M)
    (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (ReflMap.TU tr bag), IsForest (ReflMap.ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V := by
  refine (forest_or_normal Graphic.graphicParity (ReflMap.ta tr bag) (ReflMap.ta_card h3) hV).resolve_right fun ⟨N⟩ => ?_
  obtain ⟨𝓒, L, hc⟩ := ReflCubic.exists_lin h3 N
  refine Ce.contra (g := g) (μ := μ) (m := m) (κ₀ := κ₀) (𝓚 := univ.image tr) (bag := bag) (C := C) (M := M) (π := N.π) (𝓒 := 𝓒)
    ⟨H, K, N.surj, L.two_le, L.pair, L.inter, ?_⟩ hc
  intro κ hκ p hp q hq r hr hne B hB h1 h2
  obtain ⟨t, -, rfl⟩ := mem_image.1 hκ
  by_cases e1 : N.π (bag p) = N.π (bag r)
  · rw [← e1]; exact h1
  exact L.line t p hp q hq r hr hne e1 B hB h1 h2

end ReflCellsSmall.U
