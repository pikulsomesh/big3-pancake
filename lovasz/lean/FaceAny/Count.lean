import FaceAny.Special

/-! The end of the count (`lovasz/FACE_SMALL.md`, Theorem 2). -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V}

/-- two blocks share at most one part -/
lemma share {e o : ℕ} {N : Normal τ e o} {B B' : Finset N.P} (hB : B ∈ big N) (hB' : B' ∈ big N) (h : B ≠ B') :
    (B ∩ B').card ≤ 1 := N.inter B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 h

section
variable (H : Sys τ s w n Z) {N : Normal τ 4 Z.card} (hZ : ∀ z ∈ Z, N.π z = N.π s)
include H hZ

/-- **No block without the special part contains nearly all points.** -/
lemma no_large {Q : Finset N.P} (hQ : Q ∈ big N) (hs : N.π s ∉ Q)
    (h1 : 2 * n ≤ 3 * ((sg N s Q).card : ℚ)) : 5 ≤ (RR N Z s Q).card := by
  by_contra hc
  push Not at hc
  have hn := H.hn
  have M := main_ineq H N hZ
  have hFrQ : ∀ B ∈ big N, Disjoint (Fr N s) (sg N s B) := fun B hB => disjoint_left.2 fun Y h h' =>
    ((mem_Fr N).1 h).2.2 B hB (mem_filter.1 h').1
  -- parts outside the singles of `Q`
  have hout : ∀ S : Finset N.P, N.π s ∉ S → (∀ Y ∈ S, sz N Y = 1) → Disjoint S (sg N s Q) →
      S.card ≤ (RR N Z s Q).card := by
    intro S h2 h3 h4
    have : S.card = (UP N S).card := by
      rw [card_UP, card_eq_sum_ones]; exact sum_congr rfl fun Y hY => (h3 Y hY).symm
    rw [this]
    refine card_le_card fun x hx => mem_compl.2 fun h => ?_
    have hx := (mem_UP N).1 hx
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 h4 hx ((mem_UP N).1 h)
    · exact h2 (hZ x h ▸ hx)
  -- another block has few singles
  have hsm : ∀ B ∈ big N, B ≠ Q → (sg N s B).card ≤ (RR N Z s Q).card + 1 ∧
      (sg N s B).card ≤ (sg N s B \ sg N s Q).card + 1 := by
    intro B hB hne
    have h2 : (sg N s B ∩ sg N s Q).card ≤ 1 := (card_le_card (inter_subset_inter (filter_subset _ _)
      (filter_subset _ _))).trans (share hB hQ hne)
    have h3 := card_sdiff_add_card_inter (sg N s B) (sg N s Q)
    have h4 := hout (sg N s B \ sg N s Q) (fun h => sg_sp (mem_sdiff.1 h).1)
      (fun Y hY => (mem_filter.1 (mem_sdiff.1 hY).1).2.1) sdiff_disjoint
    omega
  let 𝓠 := (big N).filter fun B => B ≠ Q ∧ val N w n Z s B < 0
  have h𝓠 : ∀ B ∈ 𝓠, N.π s ∉ B ∧ (sg N s B).card = 4 ∧ od N s B = ∅ ∧ val N w n Z s B < 0 := by
    intro B hB
    obtain ⟨hB, hne, hv⟩ := mem_filter.1 hB
    have h5 : ((sg N s B).card : ℚ) ≤ 5 := by
      have := (hsm B hB hne).1
      exact_mod_cast (by omega : (sg N s B).card ≤ 5)
    have hsB : N.π s ∉ B := fun h => by
      have := (rowS H hZ h hB hv).1
      rw [Lg, card_AA] at this
      linarith
    by_contra h
    have : ¬ ((sg N s B).card = 4 ∧ od N s B = ∅) := fun h' => h ⟨hsB, h'.1, h'.2, hv⟩
    exact absurd (row H hZ hsB hB (Or.inl (by linarith)) this) (not_le.2 hv)
  have D := D_few H hZ 𝓠 (filter_subset _ _) h𝓠 (sg N s Q) (hFrQ Q hQ) 3 2 (by norm_num) le_rfl
    (by norm_num) (fun B hB => by
      have h2 := (h𝓠 B hB).2.1
      obtain ⟨hB, hne, -⟩ := mem_filter.1 hB
      have := (hsm B hB hne).2
      omega)
  change _ ≤ 2 * ((RR N Z s Q).card : ℚ) at D
  have hsum : val N w n Z s Q + ∑ B ∈ 𝓠, val N w n Z s B ≤ ∑ B ∈ big N, val N w n Z s B := by
    rw [← add_sum_erase _ _ hQ]
    refine add_le_add_right ?_ _
    have : 𝓠 = ((big N).erase Q).filter fun B => val N w n Z s B < 0 := by
      ext B; simp only [𝓠, mem_filter, mem_erase]; tauto
    rw [this, ← sum_filter_add_sum_filter_not ((big N).erase Q) (fun B => val N w n Z s B < 0)]
    have : 0 ≤ ∑ B ∈ ((big N).erase Q).filter (fun B => ¬ val N w n Z s B < 0), val N w n Z s B :=
      sum_nonneg fun B hB => not_lt.1 (mem_filter.1 hB).2
    linarith
  rcases Nat.eq_zero_or_pos (RR N Z s Q).card with h0 | h0
  · have := row_zero H hZ hs (card_eq_zero.1 h0)
    rw [h0] at D
    push_cast at D
    linarith
  · have := row_all H hZ hs hQ h0 (by omega)
    linarith

omit hZ in
/-- The two cut bounds for one large set and the rest. -/
lemma num_one {F a a' p : ℚ} (hn : 20 ≤ n) {η : ℚ} (e1 : η * (n - 1) = 3) (e2 : 0 < η) (e3 : 6 * η ≤ 1)
    (h0 : 0 ≤ F) (hF : F ≤ η * p - n + 2) (h1 : 8 * n ^ 2 ≤ 9 * (2 * F + a)) (h2 : 8 * n ^ 2 ≤ 9 * (2 * F + a'))
    (h3 : a + a' + 2 * p ≤ 2 * n ^ 2) : False := by
  have h4 : n - 2 ≤ η * p := by linarith
  have h5 : (n - 2) * (n - 1) ≤ 3 * p := by
    have : (n - 2) * (n - 1) ≤ η * p * (n - 1) := mul_le_mul_of_nonneg_right h4 (by linarith)
    have e : η * p * (n - 1) = 3 * p := by linear_combination p * e1
    linarith
  -- `F ≤ ηp - (n - 2)`, and `2p ≥ 2ηp·(n-1)/3`
  have h6 : 16 * n ^ 2 ≤ 36 * (η * p - n + 2) + 18 * n ^ 2 - 18 * p := by linarith
  have h7 : 12 * (η * p) ≤ 12 * (η * p) * ((n - 1) / 3) - 12 * (n - 2) * ((n - 1) / 3 - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : (0 : ℚ) ≤ (n - 1) / 3 - 1)]
  have h8 : η * p * ((n - 1) / 3) = p := by linear_combination (p / 3) * e1
  have h9 : 12 * (η * p) * ((n - 1) / 3) = 12 * p := by linear_combination 12 * h8
  nlinarith

/-- **There is no normal form.** -/
theorem no_normal : False := by
  have hn := H.hn
  have M := main_ineq H N hZ
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have hp := pp_le H
  let 𝓠 := (big N).filter fun B => N.π s ∉ B ∧ val N w n Z s B < 0
  let 𝓡 := (big N).filter fun B => N.π s ∈ B ∧ val N w n Z s B < 0
  have h𝓠 : ∀ B ∈ 𝓠, N.π s ∉ B ∧ (sg N s B).card = 4 ∧ od N s B = ∅ ∧ val N w n Z s B < 0 := by
    intro B hB
    obtain ⟨hB, hsB, hv⟩ := mem_filter.1 hB
    by_contra h
    have h' : ¬ ((sg N s B).card = 4 ∧ od N s B = ∅) := fun h' => h ⟨hsB, h'.1, h'.2, hv⟩
    refine absurd (row H hZ hsB hB ?_ h') (not_le.2 hv)
    rcases lt_or_ge (3 * ((sg N s B).card : ℚ)) (2 * n) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (no_large H hZ hB hsB h1)
  set D := eta n * ∑ S ∈ Fr N s, bP N w Z S - (∑ B ∈ 𝓠, val N w n Z s B +
      ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y) with hD
  have hsum : ∑ B ∈ 𝓠, val N w n Z s B + ∑ B ∈ 𝓡, val N w n Z s B ≤ ∑ B ∈ big N, val N w n Z s B := by
    have hd : Disjoint 𝓠 𝓡 := disjoint_left.2 fun B h h' => (mem_filter.1 h).2.1 (mem_filter.1 h').2.1
    rw [← sum_union hd]
    have hs : 𝓠 ∪ 𝓡 ⊆ big N := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [← sum_sdiff hs]
    have : 0 ≤ ∑ B ∈ big N \ (𝓠 ∪ 𝓡), val N w n Z s B := sum_nonneg fun B hB => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hB
      by_contra h3
      push Not at h3
      refine h2 (mem_union.2 ?_)
      by_cases h4 : N.π s ∈ B
      · exact Or.inr (mem_filter.2 ⟨h1, h4, h3⟩)
      · exact Or.inl (mem_filter.2 ⟨h1, h4, h3⟩)
    linarith
  have key : 2 * n + ∑ B ∈ 𝓡, val N w n Z s B ≤ D := by linarith
  have D1 : D ≤ eta n * pp τ w Z := D_pp H hZ 𝓠 (filter_subset _ _) fun B hB => by
    obtain ⟨h1, h2, h3, -⟩ := h𝓠 B hB; exact ⟨h1, h2, h3⟩
  have D2 : 2 * (eta n * pp τ w Z) ≤ 3 * n := by
    have := mul_le_mul_of_nonneg_left hp e2.le
    have e : eta n * (n * (n - 1)) = 3 * n := by linear_combination n * e1
    linarith
  -- the blocks with the special part
  have hR : ∀ B ∈ 𝓡, Lg n (AA N s B) ∧ FF N w Z s B ≤ 2 * n + 2 ∧
      (-2 ≤ val N w n Z s B ∨ FF N w Z s B - n ≤ val N w n Z s B) := fun B hB => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hB; exact rowS H hZ h2 h1 h3
  have hF0 : ∀ B : Finset N.P, 0 ≤ FF N w Z s B := fun B => K_nonneg H _ _
  have hsgd : ∀ B ∈ 𝓡, ∀ B' ∈ 𝓡, B ≠ B' → Disjoint (sg N s B) (sg N s B') := by
    intro B hB B' hB' hne
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hB
    obtain ⟨h1', h2', -⟩ := mem_filter.1 hB'
    refine disjoint_left.2 fun Y h h' => ?_
    have h3 := share h1 h1' hne
    have h4 : 1 < (B ∩ B').card := one_lt_card.2 ⟨N.π s, mem_inter.2 ⟨h2, h2'⟩, Y,
      mem_inter.2 ⟨(mem_filter.1 h).1, (mem_filter.1 h').1⟩, fun e => (mem_filter.1 h).2.2 e.symm⟩
    omega
  have hdis : ∀ B ∈ 𝓡, ∀ B' ∈ 𝓡, B ≠ B' → Disjoint (AA N s B) (AA N s B') := fun B hB B' hB' hne =>
    disjoint_left.2 fun x h h' => disjoint_left.1 (hsgd B hB B' hB' hne) ((mem_UP N).1 h) ((mem_UP N).1 h')
  have Lg_mono : ∀ A A' : Finset V, A ⊆ A' → Lg n A → Lg n A' := fun A A' h h' => by
    have : (A.card : ℚ) ≤ A'.card := by exact_mod_cast card_le_card h
    unfold Lg at *; linarith
  have hcut : ∀ B ∈ 𝓡, ∀ W : Finset V, Lg n W → Disjoint (AA N s B) W →
      8 * n ^ 2 ≤ 9 * (2 * FF N w Z s B + ζ τ w Z (AA N s B)) := fun B hB W hW hd =>
    cut_zeta H (AA_Z hZ) (hR B hB).1 (Lg_mono W _ (fun x hx => mem_compl.2 (disjoint_right.1 hd hx)) hW)
  have hFrsg : ∀ B ∈ 𝓡, Disjoint (Fr N s) (sg N s B) := fun B hB => disjoint_left.2 fun Y h h' =>
    ((mem_Fr N).1 h).2.2 B (mem_filter.1 hB).1 (mem_filter.1 h').1
  -- a block of four singles has at most one single in common with a block of `𝓡`
  have hone : ∀ B ∈ 𝓠, ∀ B' ∈ 𝓡, (sg N s B ∩ sg N s B').card ≤ 1 := fun B hB B' hB' => by
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hB
    obtain ⟨h1', h2', -⟩ := mem_filter.1 hB'
    exact (card_le_card (inter_subset_inter (filter_subset _ _) (filter_subset _ _))).trans
      (share h1 h1' fun e => h2 (e ▸ h2'))
  -- at most two blocks
  have h2R : 𝓡.card ≤ 2 := by
    by_contra h3
    push Not at h3
    obtain ⟨𝓢, h𝓢, hc⟩ := exists_subset_card_eq (show 3 ≤ 𝓡.card by omega)
    have h4 : ∑ B ∈ 𝓢, ζ τ w Z (AA N s B) ≤ ζ τ w Z Zᶜ := by
      rw [← zeta_biUnion 𝓢 (AA N s) fun B hB B' hB' h => hdis B (h𝓢 hB) B' (h𝓢 hB') h]
      refine zeta_mono H fun x hx => ?_
      obtain ⟨B, _, hx⟩ := mem_biUnion.1 hx
      exact mem_compl.2 (disjoint_left.1 (AA_Z hZ) hx)
    have h5 : 𝓢.card • (8 * n ^ 2) ≤ ∑ B ∈ 𝓢, (9 * (2 * (2 * n + 2)) + 9 * ζ τ w Z (AA N s B)) := by
      refine card_nsmul_le_sum _ _ _ fun B hB => ?_
      obtain ⟨B', hB', hne⟩ := exists_mem_ne (by omega : 1 < 𝓢.card) B
      have := hcut B (h𝓢 hB) (AA N s B') (hR B' (h𝓢 hB')).1 (hdis B (h𝓢 hB) B' (h𝓢 hB') hne.symm)
      have := (hR B (h𝓢 hB)).2.1
      linarith
    rw [sum_add_distrib, sum_const, ← mul_sum, hc] at h5
    have h6 := zeta_all H
    have h7 := pp_nonneg H
    simp only [nsmul_eq_mul] at h5
    push_cast at h5
    nlinarith
  -- one block that lacks at most `n - F`, and the others lack at most `2`
  have one : ∀ B ∈ 𝓡, FF N w Z s B ≤ D - n + 2 → False := by
    intro B hB hF
    have hBb := (mem_filter.1 hB).1
    have D3 := D_few H hZ 𝓠 (filter_subset _ _) h𝓠 (sg N s B) (hFrsg B hB) 3 2 (by norm_num) le_rfl
      (by norm_num) (fun B' hB' => by
        have h2 := (h𝓠 B' hB').2.1
        have h3 := hone B' hB' B hB
        have h4 := card_sdiff_add_card_inter (sg N s B') (sg N s B)
        omega)
    change D ≤ 2 * ((RR N Z s B).card : ℚ) at D3
    have hRZ : Disjoint (RR N Z s B) Z := disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h)
    have hAR : Disjoint (AA N s B) (RR N Z s B) := disjoint_left.2 fun x h hx => (mem_compl.1 hx) (mem_union_left _ h)
    have hA : (RR N Z s B ∪ Z)ᶜ = AA N s B := by
      ext x
      have : x ∈ AA N s B → x ∉ Z := fun h => disjoint_left.1 (AA_Z hZ) h
      simp only [RR, mem_compl, mem_union]; tauto
    have hK : K τ w (RR N Z s B) (RR N Z s B ∪ Z)ᶜ = FF N w Z s B := by rw [hA, K_comm]; rfl
    have h1 := K_ge H (subset_refl (RR N Z s B)) hRZ
    rw [hK] at h1
    have h0 := hF0 B
    rcases lt_or_ge (3 * ((RR N Z s B).card : ℚ)) (2 * n) with h3 | h3
    · have : (0 : ℚ) ≤ (RR N Z s B).card := Nat.cast_nonneg _
      nlinarith
    · have c1 := hcut B hB (RR N Z s B) h3 hAR
      have c2 := cut_zeta H hRZ h3 (Lg_mono (AA N s B) _
        (fun x hx => mem_compl.2 (disjoint_left.1 hAR hx)) (hR B hB).1)
      rw [hK] at c2
      have c3 : ζ τ w Z (AA N s B) + ζ τ w Z (RR N Z s B) ≤ ζ τ w Z Zᶜ := by
        rw [← zeta_union hAR]
        exact zeta_mono H fun x hx => mem_compl.2 fun h =>
          (mem_union.1 hx).elim (fun h' => disjoint_left.1 (AA_Z hZ) h' h) fun h' => disjoint_left.1 hRZ h' h
      have c4 := zeta_all H
      exact num_one H (p := pp τ w Z) hn e1 e2 e3 h0 (by linarith) c1 c2 (by linarith)
  have val0 : ∀ B ∈ 𝓡, val N w n Z s B < 0 := fun B hB => (mem_filter.1 hB).2.2
  rcases (by omega : 𝓡.card = 0 ∨ 𝓡.card = 1 ∨ 𝓡.card = 2) with h | h | h
  · rw [card_eq_zero.1 h, sum_empty] at key; linarith
  · obtain ⟨B, hB⟩ := card_eq_one.1 h
    have hB' : B ∈ 𝓡 := by rw [hB]; exact mem_singleton_self B
    rw [hB, sum_singleton] at key
    rcases (hR B hB').2.2 with h1 | h1
    · linarith
    · exact one B hB' (by linarith)
  · obtain ⟨B, B', hne, hB⟩ := card_eq_two.1 h
    have hB1 : B ∈ 𝓡 := by rw [hB]; simp
    have hB2 : B' ∈ 𝓡 := by rw [hB]; simp
    rw [hB, sum_pair hne] at key
    rcases (hR B hB1).2.2 with h1 | h1 <;> rcases (hR B' hB2).2.2 with h2 | h2
    · linarith
    · exact one B' hB2 (by linarith)
    · exact one B hB1 (by linarith)
    -- two blocks that lack at most `n - F`
    have hF : FF N w Z s B + FF N w Z s B' ≤ D := by linarith
    let P := sg N s B ∪ sg N s B'
    have hsP : N.π s ∉ P := fun h => (mem_union.1 h).elim sg_sp sg_sp
    have hPA : UP N P = AA N s B ∪ AA N s B' := by
      ext x; simp only [P, AA, mem_UP, mem_union]
    have D3 := D_few H hZ 𝓠 (filter_subset _ _) h𝓠 P
      (disjoint_union_right.2 ⟨hFrsg B hB1, hFrsg B' hB2⟩) 2 3 (by norm_num) (by norm_num)
      (by norm_num) (fun Q hQ => by
        have h2 := (h𝓠 Q hQ).2.1
        have h3 := hone Q hQ B hB1
        have h3' := hone Q hQ B' hB2
        have h4 := card_sdiff_add_card_inter (sg N s Q) P
        have h5 : (sg N s Q ∩ P).card ≤ (sg N s Q ∩ sg N s B).card + (sg N s Q ∩ sg N s B').card := by
          rw [inter_union_distrib_left]; exact card_union_le _ _
        omega)
    set R := (UP N P ∪ Z)ᶜ with hRdef
    change D ≤ 3 * (R.card : ℚ) at D3
    have hRZ : Disjoint R Z := disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h)
    have hPR : Disjoint (AA N s B ∪ AA N s B') R := disjoint_left.2 fun x h hx =>
      (mem_compl.1 hx) (mem_union_left _ (hPA ▸ h))
    have hPZ : Disjoint (UP N P) Z := UP_Z N hZ hsP
    have hAA := hdis B hB1 B' hB2 hne
    have hA : (R ∪ Z)ᶜ = AA N s B ∪ AA N s B' := by
      ext x
      have : x ∈ UP N P → x ∉ Z := fun h => disjoint_left.1 hPZ h
      rw [← hPA]
      simp only [hRdef, mem_compl, mem_union]; tauto
    have hRc : ∀ C C' : Finset N.P, Disjoint (AA N s C) R → K τ w (AA N s C) R ≤ FF N w Z s C := fun C _ hd =>
      K_mono H (subset_refl _) fun x hx => mem_compl.2 fun h =>
        (mem_union.1 h).elim (fun h' => disjoint_left.1 hd h' hx) fun h' => disjoint_left.1 hRZ hx h'
    have hKR : K τ w R (R ∪ Z)ᶜ ≤ FF N w Z s B + FF N w Z s B' := by
      rw [hA, K_comm]
      exact (K_union H _ _ _).trans (add_le_add
        (hRc B B (disjoint_of_subset_left subset_union_left hPR))
        (hRc B' B' (disjoint_of_subset_left subset_union_right hPR)))
    have h1 := K_ge H (subset_refl R) hRZ
    have a1 := hF0 B
    have a2 := hF0 B'
    rcases lt_or_ge (3 * (R.card : ℚ)) (2 * n) with h3 | h3
    · rcases Nat.eq_zero_or_pos R.card with h4 | h4
      · -- the two blocks contain all points, and no triple joins them
        rw [h4] at D3
        push_cast at D3
        have ne : ∀ C ∈ 𝓡, (AA N s C).Nonempty := fun C hC => by
          rw [← card_pos]
          have := (hR C hC).1
          unfold Lg at this
          have : (0 : ℚ) < (AA N s C).card := by linarith
          exact_mod_cast this
        obtain ⟨x, hx⟩ := ne B' hB2
        have := H.conn (AA N s B) (AA_Z hZ) (ne B hB1)
          ⟨x, disjoint_right.1 hAA hx, disjoint_left.1 (AA_Z hZ) hx⟩
        change 0 < FF N w Z s B at this
        linarith
      · have h4 : (1 : ℚ) ≤ R.card := by exact_mod_cast h4
        nlinarith
    · have c1 := hcut B hB1 _ (hR B' hB2).1 hAA
      have c2 := hcut B' hB2 _ (hR B hB1).1 hAA.symm
      have c3 := cut_zeta H hRZ h3 (Lg_mono (AA N s B) _ (fun x hx => mem_compl.2
        (disjoint_left.1 hPR (mem_union_left _ hx))) (hR B hB1).1)
      have c4 : ζ τ w Z (AA N s B) + ζ τ w Z (AA N s B') + ζ τ w Z R ≤ ζ τ w Z Zᶜ := by
        rw [← zeta_union hAA, ← zeta_union hPR]
        refine zeta_mono H fun x hx => mem_compl.2 fun h => ?_
        rcases mem_union.1 hx with h' | h'
        · exact disjoint_left.1 hPZ (hPA ▸ h') h
        · exact disjoint_left.1 hRZ h' h
      have c5 := zeta_all H
      have c6 := pp_nonneg H
      nlinarith

end

end FaceAny
