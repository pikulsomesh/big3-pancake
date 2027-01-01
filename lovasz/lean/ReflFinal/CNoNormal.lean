import ReflFinal.CPay

/-! The account for the system of triples: there is no normal partition, for every `m ≥ 10000`. -/

namespace ReflFinal.Ch

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt sng cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n e : ℕ}

section
variable (H : SysB τ w m n e) (N : Normal τ)
include H

/-- **The blocks are paid**, up to exceptional blocks. -/
lemma pay {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShB N m B Y (x Y)) :
    (B.card : ℚ) - wt B.card - (if Exc N m B then 2 else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hM := m_pos H
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨
        wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (B.card : ℚ) - wt B.card ≤ 2 := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hcT0 : ∀ Y, (0 : ℚ) ≤ (cT N B Y : ℚ) / m := fun Y => by positivity
  have hO1 : ∀ Y ∈ O, (8 / 9 : ℚ) ≤ x Y := fun Y hY => by
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      linarith [hcT0 Y]
  have hOs : (8 / 9 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO1
  have hS1 : ∀ Y ∈ S, ((∑ t, ct N Y t : ℕ) : ℚ) / m - (cT N B Y : ℚ) / m ≤ 4 * x Y := fun Y hY => by
    have h1 := (part_B H N Y).2.1
    have h2 := wP_le H N Y
    rw [hS Y hY] at h2
    have h2 : (wP N w Y : ℚ) ≤ 2 := by exact_mod_cast h2
    have h3 : (cT N B Y : ℚ) / m ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / m := by
      gcongr; exact_mod_cast cT_le_deg N B Y
    rcases (hx Y (hSB hY)).one (hS Y hY) with h | h <;> linarith [hcT0 Y]
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => by
    have h3 : (cT N B Y : ℚ) / m ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / m := by
      gcongr; exact_mod_cast cT_le_deg N B Y
    linarith [hS1 Y hY]
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : Exc N m B
  · rw [ite_eq_left hexc, hsum]; linarith
  rw [ite_eq_right hexc, sub_zero, hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    linarith
  by_cases hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y'
  swap
  · -- two large parts
    push Not at hone
    obtain ⟨Y, hY, Y', hY', h1, h2, hne⟩ := hone
    have mO : ∀ Y ∈ B, 3 ≤ sz N Y → Y ∈ O := fun Y hY h => by
      rw [← hSO, mem_union] at hY
      exact hY.resolve_left fun h' => by have := hS Y h'; omega
    have h3 : ∑ Y ∈ ({Y, Y'} : Finset N.P), x Y ≤ ∑ Y ∈ O, x Y :=
      sum_le_sum_of_subset_of_nonneg (fun W hW => by
        rw [mem_insert, mem_singleton] at hW
        rcases hW with rfl | rfl
        exacts [mO _ hY h1, mO _ hY' h2]) fun W hW _ => by linarith [hO1 W hW]
    rw [sum_pair hne] at h3
    have := (hx Y hY).three h1
    have := (hx Y' hY').three h2
    linarith [hcT0 Y, hcT0 Y']
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sng N B := by
    ext x
    simp only [hA, sng, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  have hAc : A.card ≤ S.card := by
    refine card_le_card_of_injOn N.π (fun y hy => (mem_filter.1 (mem_coe.1 hy)).2) ?_
    intro y hy z hz h
    exact one_inj N (hS _ (mem_filter.1 (mem_coe.1 hz)).2) h
  have hAc' : S.card ≤ A.card := by
    refine (card_le_card (t := A.image N.π) fun Y hY => ?_).trans card_image_le
    obtain ⟨y, rfl⟩ := N.surj Y
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hY⟩)
  by_cases hbig : m ≤ 3 * A.card
  · -- a large cut
    have h1 := (H.cut A hbig (by rw [hAs]; exact not_lt.1 hexc)).trans (cutZ N hSO)
    have h2 : (cC N B S : ℚ) / m ≤ 4 * ∑ Y ∈ S, x Y := by
      have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
        simp only [cC, cT]
        rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [zero_add]
        · rw [sum_const_zero, add_zero]
      have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
        rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
      rw [h2', sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      have := hS1 Y hY
      rw [sub_div]; linarith
    have h1' : (50 * m : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := by exact_mod_cast h1
    have h4 : (50 : ℚ) ≤ (cC N B S : ℚ) / m + (∑ Y ∈ O, (cT N B Y : ℚ)) / m := by
      rw [← add_div, le_div_iff₀ hM]; linarith
    have h5 : ∀ Y ∈ O, sz N Y = 2 ∧ (cT N B Y : ℚ) / m ≤ 4 ∨ 1 + (cT N B Y : ℚ) / m / 50 ≤ x Y := by
      intro Y hY
      rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
      · left
        refine ⟨h, ?_⟩
        have h6 := (part_B H N Y).2.1
        have h7 := wP_le H N Y
        rw [h] at h7
        have h7 : (wP N w Y : ℚ) ≤ 4 := by exact_mod_cast h7
        have h8 : (cT N B Y : ℚ) / m ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / m := by
          gcongr; exact_mod_cast cT_le_deg N B Y
        linarith
      · exact Or.inr ((hx Y (hOB hY)).three h)
    rw [sum_div] at h4
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · rw [card_eq_zero] at h0
      rw [h0, sum_empty] at h4 ⊢
      linarith
    · obtain ⟨Z, hZ⟩ := card_eq_one.1 h0
      have h6 := h5 Z (by rw [hZ]; simp)
      have h7 := hO1 Z (by rw [hZ]; simp)
      rw [hZ, sum_singleton] at h4 ⊢
      rcases h6 with ⟨-, h6⟩ | h6 <;> linarith
    · obtain ⟨Z, Z', hne, hZ⟩ := card_eq_two.1 h0
      have h6 := h5 Z (by rw [hZ]; simp)
      have h7 := hO1 Z (by rw [hZ]; simp)
      have h6' := h5 Z' (by rw [hZ]; simp)
      have h7' := hO1 Z' (by rw [hZ]; simp)
      rw [hZ, sum_pair hne] at h4 ⊢
      rcases h6 with ⟨-, h6⟩ | h6 <;> rcases h6' with ⟨-, h6'⟩ | h6' <;> linarith
  push Not at hbig
  rcases pay_few H N hSO hS hO hj x hx hone (by omega) with hsmall | h
  swap
  · linarith
  have hSs' : (1 / 2 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hsmall
  have hs : ∀ k : ℕ, k ≤ S.card → (k : ℚ) ≤ S.card := fun k h => by exact_mod_cast h
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have := hs 3 (by omega); push_cast at this; linarith
    · have := hs 4 (by omega); push_cast at this; linarith
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have := hs 2 (by omega); push_cast at this; linarith
    · have := hs 3 (by omega); push_cast at this; linarith
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · have := hs 2 (by omega); push_cast at this; linarith

include N in
/-- **No normal partition.** -/
theorem no_normal : False := by
  have hM := m_pos H
  choose x hx using fun Y => exists_share H N Y
  have h1 : ∑ Y : N.P, gB N m Y ≤ Fintype.card V - 2 * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gB N m Y = ∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P +
        26 / 17 * ((∑ Y : N.P, (cL N Y : ℚ)) / m - (∑ Y : N.P, (cQ N Y : ℚ)) / m) := by
      simp only [gB, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hM.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤ ∑ Y, gB N m Y + ∑ B ∈ big N, (B.card : ℚ) := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let E := (big N).filter fun B => Exc N m B
  have h4 : ∑ B ∈ big N, (B.card : ℚ) - ∑ B ∈ big N, (wt B.card : ℚ) - E.card * 2 ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay H N hB (fun Y => x Y B) fun Y hY =>
      (hx Y).2 B (mem_filter.2 ⟨hB, hY⟩)
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  -- at most one exceptional block
  have hE1 : E.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h5 := N.inter B (mem_filter.1 hBb).1 C (mem_filter.1 hCb).1 hne
    have h7 : (sng N B ∩ sng N C).card ≤ 1 := by
      refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
      · obtain ⟨h7, h8⟩ := mem_inter.1 hy
        exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
      · exact one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
    have h8 := card_add_card_compl (sng N B ∩ sng N C)
    rw [compl_inter] at h8
    have h9 := card_union_le (sng N B)ᶜ (sng N C)ᶜ
    have h10 := H.tot
    have h11 := H.hm
    unfold Exc at hB hC
    omega
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  linarith

end

end ReflFinal.Ch
