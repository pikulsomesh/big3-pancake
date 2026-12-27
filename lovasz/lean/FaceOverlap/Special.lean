import FaceOverlap.Rows

/-! Blocks that contain all but a few points, and the blocks with the special part, when all points of
`P` are in one part. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K μ_add μ_mul μ_sum μ_le μ_nonneg μ_congr μ_card μ_pos np_pos np_add np_mono np_sum
  np_biUnion inc pairs PY mem_PY ct_eq card_PY PY_disj ct_le_sz UP mem_UP UP_eq card_UP np_UP wt_ge wt_odd)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m l : ℚ} {P : Finset V}

/-- the weight of the triples at `P` -/
noncomputable def Z0 (τ : T → Finset V) (w : ℚ) (P : Finset V) : ℚ := μ w fun t => if 0 < np τ P t then 1 else 0

section
variable {N : Normal τ} {B : Finset N.P}

lemma single_inj {x y : V} (hx : x ∈ AA N P B) (h : N.π x = N.π y) : x = y := by
  have h1 := (mem_filter.1 ((mem_UP N).1 hx)).2.2
  rw [← card_PY] at h1
  exact card_le_one.1 h1.le _ ((mem_PY N).2 rfl) _ ((mem_PY N).2 h.symm)

variable (H : Sys τ w n m P)
include H

omit H in
/-- a triple with three parts in a block has no special part there, so no point in `P` -/
lemma clean_of (hs : ∀ Y ∈ Sp N P, Y ∉ B) {t : T} (h : In3 N B t) : np τ P t = 0 := by
  by_contra h'
  obtain ⟨x, hx, hxP⟩ := np_pos.1 (Nat.pos_of_ne_zero h')
  exact hs _ (mem_Sp.2 ⟨x, hxP, rfl⟩) (h.2 ((mem_im N).2 ⟨x, hx, rfl⟩))

/-- A triple at `P` has at most one point among the singles of a block. -/
lemma at_most_one (hB : B ∈ big N) (hP : ∀ t, In3 N B t → np τ P t = 0) {t : T} (ht : 0 < np τ P t) :
    np τ (AA N P B) t ≤ 1 := by
  by_contra h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [np] at h; omega :
    1 < ((τ t).filter fun x => x ∈ AA N P B).card)
  obtain ⟨hx, hxA⟩ := mem_filter.1 hx
  obtain ⟨hy, hyA⟩ := mem_filter.1 hy
  obtain ⟨z, hz, hzP⟩ := np_pos.1 ht
  have h1 : N.π x ≠ N.π y := fun h => hxy (single_inj hxA h)
  have hns : ∀ x ∈ AA N P B, N.π x ≠ N.π z := fun x hx h =>
    (mem_filter.1 ((mem_UP N).1 hx)).2.1 (mem_Sp.2 ⟨z, hzP, h.symm⟩)
  have h2 : ({N.π x, N.π y, N.π z} : Finset N.P) ⊆ im N t := by
    intro Y hY
    simp only [mem_insert, mem_singleton] at hY
    rcases hY with rfl | rfl | rfl
    exacts [(mem_im N).2 ⟨_, hx, rfl⟩, (mem_im N).2 ⟨_, hy, rfl⟩, (mem_im N).2 ⟨_, hz, rfl⟩]
  have h3 := card_le_card h2
  rw [card_insert_of_notMem (by simp [h1, hns x hxA]), card_pair (hns y hyA)] at h3
  have h4 : (im N t).card ≤ 3 := (card_image_le).trans (H.card3 t).le
  obtain ⟨C, hC, hc⟩ := exists_big H N (by omega : (im N t).card = 3)
  have e : B = C := big_eq hB hC h1 (mem_filter.1 ((mem_UP N).1 hxA)).1 (mem_filter.1 ((mem_UP N).1 hyA)).1
    (hc.2 ((mem_im N).2 ⟨_, hx, rfl⟩)) (hc.2 ((mem_im N).2 ⟨_, hy, rfl⟩))
  have := hP t (e ▸ hc)
  omega

/-- The triples at `P` have a point outside the singles of the block. -/
lemma Z0_le (hB : B ∈ big N) (hP : ∀ t, In3 N B t → np τ P t = 0) : Z0 τ w P ≤ (RR N P B).card * m := by
  have h1 : Z0 τ w P ≤ ∑ x ∈ RR N P B, zt τ w P x := by
    simp only [zt]
    rw [← μ_sum, Z0]
    refine μ_le H.wpos fun t => ?_
    by_cases h : 0 < np τ P t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    have h2 := at_most_one H hB hP h
    have h3 := H.np_split (AA_P (N := N) (B := B)) t
    have h4 := H.one t
    simp only [h, and_true, ite_true]
    rw [← np_sum]
    change _ ≤ np τ (AA N P B ∪ P)ᶜ t
    omega
  refine h1.trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => H.zt_le (disjoint_left.1 RR_P hx)

lemma Z0_pos : 0 < Z0 τ w P := by
  obtain ⟨t, ht⟩ := H.ex
  exact μ_pos H.wpos (t := t) (by rw [ite_eq_left ht]; exact Nat.one_pos)

lemma RR_pos (hB : B ∈ big N) (hP : ∀ t, In3 N B t → np τ P t = 0) : 1 ≤ (RR N P B).card := by
  by_contra h
  have h1 := Z0_le H hB hP
  rw [show (RR N P B).card = 0 by omega, Nat.cast_zero, zero_mul] at h1
  linarith [Z0_pos H]

omit H in
lemma card_out_eq : (AA N P B).card + (RR N P B).card = Pᶜ.card := by
  rw [RR, ← card_union_of_disjoint (disjoint_left.2 fun x hx h => (mem_compl.1 h) (mem_union_left _ hx))]
  congr 1
  ext x
  have : x ∈ AA N P B → x ∉ P := fun h => disjoint_left.1 AA_P h
  simp only [mem_union, mem_compl]; tauto

/-- Two blocks cannot both contain nearly all points as singles. -/
lemma near_unique {C : Finset N.P} (hB : B ∈ big N) (hC : C ∈ big N) (h1 : (RR N P B).card ≤ 4)
    (h2 : (RR N P C).card ≤ 4) : B = C := by
  by_contra hne
  have h3 : (AA N P B ∩ AA N P C).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    by_contra hxy
    exact hne (big_eq hB hC (fun h => hxy (single_inj hx1 h)) (mem_filter.1 ((mem_UP N).1 hx1)).1
      (mem_filter.1 ((mem_UP N).1 hy1)).1 (mem_filter.1 ((mem_UP N).1 hx2)).1
      (mem_filter.1 ((mem_UP N).1 hy2)).1)
  have h4 := card_union_add_card_inter (AA N P B) (AA N P C)
  have h5 : (AA N P B ∪ AA N P C).card ≤ Pᶜ.card := card_le_card fun x hx => by
    rcases mem_union.1 hx with h | h <;> exact mem_compl.2 (disjoint_left.1 AA_P h)
  have h6 := card_out_eq (N := N) (P := P) (B := B)
  have h7 := card_out_eq (N := N) (P := P) (B := C)
  have h8 := H.card_out
  have h9 : (Pᶜ.card : ℚ) ≤ 9 := by exact_mod_cast (by omega : Pᶜ.card ≤ 9)
  linarith [H.hn]

/-- at most one block lacks something -/
lemma sum_val {f : Finset N.P → ℚ} (h : ∀ B ∈ big N, 0 ≤ f B ∨ (RR N P B).card ≤ 4 ∧ -(2 * n) < f B) :
    -(2 * n) < ∑ B ∈ big N, f B := by
  have hn := H.hn
  by_cases hb : ∃ B ∈ big N, f B < 0
  · obtain ⟨B, hB, hf⟩ := hb
    obtain ⟨h1, h2⟩ := (h B hB).resolve_left (by linarith)
    rw [← add_sum_erase _ _ hB]
    have : 0 ≤ ∑ C ∈ (big N).erase B, f C := sum_nonneg fun C hC => by
      obtain ⟨hne, hC⟩ := mem_erase.1 hC
      exact (h C hC).resolve_right fun h3 => hne (near_unique H hC hB h3.1 h1)
    linarith
  · push Not at hb
    linarith [sum_nonneg hb]

/-- incidences of an ordinary part outside the block -/
lemma out_le {Y : N.P} (hY : Y ∉ Sp N P) :
    μ w (fun t => if In3 N B t then 0 else ct N Y t) + tt N w B Y ≤ n * sz N Y := by
  have e3 : ∑ x ∈ PY N Y, dg τ w x ≤ n * sz N Y := by
    rw [← card_PY, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => H.deg_le x (disjoint_left.1 (PY_P hY) hx)
  refine le_trans (le_of_eq ?_) e3
  rw [Sys.sum_dg, tt, ← μ_add]
  exact μ_congr fun t => by
    change _ = np τ (PY N Y) t
    rw [← ct_eq]; split_ifs <;> simp

/-- triples from the singles of a block to other points outside `P` -/
lemma FF_le {Y₀ : N.P} {S : Finset N.P} : K τ w (AA N P B) (AA N P B ∪ UP N S ∪ P)ᶜ ≤
    CC N w P B + uu N w P B Y₀ + ∑ Y ∈ (od N P B).erase Y₀ \ S, tt N w B Y := by
  rw [CC, tt_sum, uu, K, ← μ_add, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : 0 < np τ (AA N P B) t ∧ 0 < np τ (AA N P B ∪ UP N S ∪ P)ᶜ t
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  by_cases h5 : In3 N B t
  · simp only [h5, ite_true]
    obtain ⟨x, hx, hx'⟩ := np_pos.1 h.2
    simp only [mem_compl, mem_union, not_or] at hx'
    by_cases hs : N.π x = Y₀
    · have : 0 < np τ (PY N Y₀ \ P) t := np_pos.2 ⟨x, hx, mem_sdiff.2 ⟨(mem_PY N).2 hs, hx'.2⟩⟩
      omega
    · have hxB := h5.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
      rw [← sg_od (N := N) (P := P) (B := B)] at hxB
      have hx2 : N.π x ∈ od N P B := (mem_union.1 hxB).resolve_left fun h => hx'.1.1 ((mem_UP N).2 h)
      have := one_le_sum N hx (mem_sdiff.2 ⟨mem_erase.2 ⟨hs, hx2⟩, fun h => hx'.1.2 ((mem_UP N).2 h)⟩)
      omega
  · simp only [h5, ite_false]; omega

/-- the cut condition for a block with one pair -/
lemma pair_cut {Y₀ Y : N.P} (hS : Sp N P = {Y₀}) (h0 : Y₀ ∈ B)
    (cut : ∀ W : Finset V, Disjoint W P → 2 * n ≤ 3 * W.card → 2 * n ≤ 3 * (W ∪ P)ᶜ.card →
      11 / 5 * n ≤ K τ w W (W ∪ P)ᶜ) (hY : (od N P B).erase Y₀ = {Y}) (hk : sz N Y = 2)
    (hs : 2 * n ≤ 3 * ((sg N P B).card : ℚ)) (h : 2 * n + 12 ≤ 3 * ((RR N P B).card : ℚ)) :
    2 ≤ CC N w P B + uu N w P B Y₀ := by
  have hn := H.hn
  have hsp : Y₀ ∈ Sp N P := by rw [hS]; exact mem_singleton_self _
  have hod : Y₀ ∈ od N P B := mem_filter.2 ⟨h0, fun h => h.1 hsp⟩
  have hYe : Y ∈ (od N P B).erase Y₀ := by rw [hY]; exact mem_singleton_self Y
  have hYB := mem_of_mem_erase hYe
  have hYs : Y ∉ Sp N P := fun h => by rw [hS, mem_singleton] at h; exact (mem_erase.1 hYe).1 h
  have hS1 : ∀ X ∈ ({Y} : Finset N.P), X ∉ Sp N P := by simpa using hYs
  have hS2 : ({Y} : Finset N.P) ⊆ od N P B := singleton_subset_iff.2 hYB
  have f1 := FF_le H (N := N) (B := B) (Y₀ := Y₀) (S := {Y})
  rw [hY, sdiff_self, bot_eq_empty, sum_empty, add_zero] at f1
  have hd : Disjoint (AA N P B) (UP N {Y}) := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hS2 ((mem_UP N).1 hx'))
  have hW : Disjoint (AA N P B ∪ UP N {Y}) P := disjoint_union_left.2 ⟨AA_P, UP_P hS1⟩
  have hWc : (AA N P B ∪ UP N {Y}).card = (sg N P B).card + 2 := by
    rw [card_union_of_disjoint hd, card_AA, card_UP, sum_singleton, hk]
  obtain ⟨r1, r2⟩ := RR_card hS2 hS1
  rw [sum_singleton, hk] at r2
  push_cast at r2
  have e1 : (AA N P B ∪ UP N {Y} ∪ P)ᶜ = RR N P B \ UP N {Y} := by
    ext x; simp only [RR, mem_compl, mem_union, mem_sdiff]; tauto
  have c1 := cut _ (AA_P (N := N) (B := B)) (by rw [card_AA]; exact hs) (by
    change _ ≤ 3 * ((RR N P B).card : ℚ); linarith)
  have c2 := cut _ hW (by rw [hWc]; push_cast; linarith) (by rw [e1, r2]; linarith)
  have f0 := FF_le H (N := N) (B := B) (Y₀ := Y₀) (S := ∅)
  have hU0 : UP N (∅ : Finset N.P) = ∅ := by ext x; simp [mem_UP]
  rw [hU0, union_empty, sdiff_empty, hY, sum_singleton] at f0
  have o1 := out_le H (B := B) hYs
  rw [hk] at o1
  push_cast at o1
  have c4 : K τ w (AA N P B ∪ UP N {Y}) (AA N P B ∪ UP N {Y} ∪ P)ᶜ ≤
      K τ w (AA N P B) (AA N P B ∪ UP N {Y} ∪ P)ᶜ + μ w (fun t => if In3 N B t then 0 else ct N Y t) := by
    rw [K, K, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    rw [np_add hd, np_UP, sum_singleton]
    by_cases h5 : In3 N B t
    · have a1 := In3_sum (P := P) H.card3 h5
      rw [← sum_erase_add _ _ hod, hY, sum_singleton] at a1
      have a2 := In3_le H.card3 h5 Y
      have a3 := In3_le H.card3 h5 Y₀
      split_ifs <;> omega
    · rw [ite_eq_right h5]; split_ifs <;> omega
  linarith

/-- **Blocks with the special part**, when all points of `P` are in it. In the last case the singles and
the other points are many, and there are no other parts. -/
lemma rowS_gen {Y₀ : N.P} (hS : Sp N P = {Y₀}) (hB : B ∈ big N) (h0 : Y₀ ∈ B)
    (pair : ∀ Y, (od N P B).erase Y₀ = {Y} → sz N Y = 2 → 2 * n ≤ 3 * ((sg N P B).card : ℚ) →
      2 * n + 12 ≤ 3 * ((RR N P B).card : ℚ) → 2 ≤ CC N w P B + uu N w P B Y₀) :
    0 ≤ val N w n 1 P B ∨ ((RR N P B).card ≤ 4 ∧ -(2 * n) < val N w n 1 P B) ∨
      (2 * n ≤ 3 * ((AA N P B).card : ℚ) ∧ 2 * n + 12 ≤ 3 * ((RR N P B).card : ℚ) ∧
        K τ w (AA N P B) (AA N P B ∪ P)ᶜ - n ≤ val N w n 1 P B) := by
  have hn := H.hn
  have hsp : Y₀ ∈ Sp N P := by rw [hS]; exact mem_singleton_self _
  have hod : Y₀ ∈ od N P B := mem_filter.2 ⟨h0, fun h => h.1 hsp⟩
  have hns : ∀ Y ∈ (od N P B).erase Y₀, Y ∉ Sp N P := fun Y hY h => by
    rw [hS, mem_singleton] at h; exact (mem_erase.1 hY).1 h
  have h3B : 3 ≤ B.card := (mem_filter.1 hB).2
  have hNB := card_B (N := N) (P := P) (B := B)
  rw [← card_erase_add_one hod] at hNB
  have hNq : (B.card : ℚ) = (sg N P B).card + ((od N P B).erase Y₀).card + 1 := by
    exact_mod_cast (by omega : B.card = (sg N P B).card + ((od N P B).erase Y₀).card + 1)
  have hC := CC_nonneg H (N := N) (B := B)
  have hU := uu_nonneg H N (P := P) B Y₀
  have w1 := wt_ge B.card
  have v2 := val_eq H (N := N) (B := B) (l := 1)
  rw [← sum_erase_add _ _ hod, show xx N w n 1 P B Y₀ = uu N w P B Y₀ by rw [xx, ite_eq_left hsp, one_mul]] at v2
  have v3 := card_nsmul_le_sum ((od N P B).erase Y₀) (xx N w n 1 P B) (-2) fun Y hY =>
    xx_ge H zero_le_one (mem_of_mem_erase hY)
  rw [nsmul_eq_mul] at v3
  have hc : (RR N P B).card ≤ 4 ∨ (5 : ℚ) ≤ (RR N P B).card := by
    rcases le_or_gt (RR N P B).card 4 with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
  swap
  · left
    rw [wt_odd hp, hNq] at v2
    have : (0 : ℚ) ≤ ((od N P B).erase Y₀).card := Nat.cast_nonneg _
    nlinarith
  rcases (by omega : ((od N P B).erase Y₀).card = 0 ∨ ((od N P B).erase Y₀).card = 1 ∨
    2 ≤ ((od N P B).erase Y₀).card) with h | h | h
  · -- only singles
    have h' := card_eq_zero.1 h
    have f0 := FF_le H (N := N) (B := B) (Y₀ := Y₀) (S := ∅)
    have hU0 : UP N (∅ : Finset N.P) = ∅ := by ext x; simp [mem_UP]
    rw [hU0, union_empty, sdiff_empty, h', sum_empty, add_zero] at f0
    rw [h', sum_empty, zero_add] at v2
    rw [h] at hNq hNB
    push_cast at hNq
    have hv : CC N w P B + uu N w P B Y₀ - n ≤ val N w n 1 P B := by nlinarith
    rcases hc with hc | hc
    · exact Or.inr (Or.inl ⟨hc, by linarith⟩)
    have hb3 : (3 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 3 ≤ (sg N P B).card)
    have k1 := H.K_ge (subset_refl (AA N P B)) AA_P
    rw [card_AA] at k1
    have k2 := H.K_ge (subset_refl (RR N P B)) RR_P
    have k3 : K τ w (RR N P B) (RR N P B ∪ P)ᶜ ≤ K τ w (AA N P B) (AA N P B ∪ P)ᶜ := by
      rw [FaceAny.K_comm]
      refine K_mono H.wpos (fun x hx => ?_) subset_rfl
      simp only [RR, mem_compl, mem_union, not_or, not_and, not_not] at hx
      by_contra h
      exact hx.2 (hx.1 h)
    rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
    · left
      have : 2 * n ≤ (sg N P B).card * (n + 5 - (sg N P B).card) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hb3) (sub_nonneg.2 hs.le)]
      linarith
    · rcases le_total (3 * ((RR N P B).card : ℚ)) (2 * n + 12) with h | h
      · left
        have := (deg_c hn hc h).1; linarith
      · exact Or.inr (Or.inr ⟨by rw [card_AA]; exact hs, h, by linarith⟩)
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYe : Y ∈ (od N P B).erase Y₀ := by rw [hY]; exact mem_singleton_self Y
    have hYB := mem_of_mem_erase hYe
    have hYs := hns Y hYe
    rw [h] at hNq hNB
    rw [hY, sum_singleton] at v2
    push_cast at hNq
    have hv : CC N w P B + uu N w P B Y₀ + xx N w n 1 P B Y ≤ val N w n 1 P B := by nlinarith
    have ht := tt_nonneg H N B Y
    rcases (xx_od H (l := 1) hYB).resolve_left (fun h => hYs h.1) with ⟨-, ⟨hk, hx⟩ | ⟨-, hx⟩⟩
    swap
    · left
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (shr_ge (sz N Y))) ht
      linarith
    rw [hx] at hv
    rcases hc with hc | hc
    · exact Or.inr (Or.inl ⟨hc, by linarith⟩)
    left
    suffices 2 ≤ CC N w P B + uu N w P B Y₀ by linarith
    have hS1 : ∀ X ∈ ({Y} : Finset N.P), X ∉ Sp N P := by simpa using hYs
    have hS2 : ({Y} : Finset N.P) ⊆ od N P B := singleton_subset_iff.2 hYB
    have f1 := FF_le H (N := N) (B := B) (Y₀ := Y₀) (S := {Y})
    rw [hY, sdiff_self, bot_eq_empty, sum_empty, add_zero] at f1
    have hd : Disjoint (AA N P B) (UP N {Y}) := disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hS2 ((mem_UP N).1 hx'))
    have hW : Disjoint (AA N P B ∪ UP N {Y}) P := disjoint_union_left.2 ⟨AA_P, UP_P hS1⟩
    have hWc : (AA N P B ∪ UP N {Y}).card = (sg N P B).card + 2 := by
      rw [card_union_of_disjoint hd, card_AA, card_UP, sum_singleton, hk]
    have hb2 : (2 : ℚ) ≤ (sg N P B).card := by exact_mod_cast (by omega : 2 ≤ (sg N P B).card)
    have k1 := H.K_ge (subset_union_left : AA N P B ⊆ AA N P B ∪ UP N {Y}) hW
    rw [hWc, card_AA] at k1
    push_cast at k1
    rcases lt_or_ge (3 * ((sg N P B).card : ℚ)) (2 * n) with hs | hs
    · have : 4 ≤ (sg N P B).card * (n + 5 - ((sg N P B).card + 2)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hb2) (sub_nonneg.2 hs.le)]
      linarith
    obtain ⟨r1, r2⟩ := RR_card hS2 hS1
    rw [sum_singleton, hk] at r2
    push_cast at r2
    have e1 : (AA N P B ∪ UP N {Y} ∪ P)ᶜ = RR N P B \ UP N {Y} := by
      ext x; simp only [RR, mem_compl, mem_union, mem_sdiff]; tauto
    rcases le_total (3 * ((RR N P B).card : ℚ)) (2 * n + 12) with h | h
    · have k2 := H.K_ge (A := RR N P B \ UP N {Y}) sdiff_subset RR_P
      rw [r2] at k2
      have k3 : K τ w (RR N P B \ UP N {Y}) (RR N P B ∪ P)ᶜ ≤ K τ w (AA N P B) (AA N P B ∪ UP N {Y} ∪ P)ᶜ := by
        rw [FaceAny.K_comm, e1]
        refine K_mono H.wpos (fun x hx => ?_) subset_rfl
        simp only [RR, mem_compl, mem_union, not_or, not_and, not_not] at hx
        by_contra h
        exact hx.2 (hx.1 h)
      have := (deg_c hn hc h).2.1; linarith
    · exact pair Y hY hk hs h
  · left
    have h' : (2 : ℚ) ≤ ((od N P B).erase Y₀).card := by exact_mod_cast h
    nlinarith

/-- The same, if the cuts are large. -/
lemma rowS {Y₀ : N.P} (hS : Sp N P = {Y₀}) (hB : B ∈ big N) (h0 : Y₀ ∈ B)
    (cut : ∀ W : Finset V, Disjoint W P → 2 * n ≤ 3 * W.card → 2 * n ≤ 3 * (W ∪ P)ᶜ.card →
      11 / 5 * n ≤ K τ w W (W ∪ P)ᶜ) :
    0 ≤ val N w n 1 P B ∨ (RR N P B).card ≤ 4 ∧ -(2 * n) < val N w n 1 P B := by
  rcases rowS_gen H hS hB h0 (fun Y hY hk => pair_cut H hS h0 cut hY hk) with h | h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr h
  · have := cut _ (AA_P (N := N) (B := B)) h1 (by change _ ≤ 3 * ((RR N P B).card : ℚ); linarith)
    exact Or.inl (by linarith [H.hn])

/-- **No normal form with all points of `P` in one part** (the count of Theorem 3). -/
theorem no_normal_one {Y₀ : N.P} (hS : Sp N P = {Y₀})
    (cut : ∀ W : Finset V, Disjoint W P → 2 * n ≤ 3 * W.card → 2 * n ≤ 3 * (W ∪ P)ᶜ.card →
      11 / 5 * n ≤ K τ w W (W ∪ P)ᶜ) : False := by
  have hn := H.hn
  have h1 := account H N (xx N w n 1 P) (fun Y => if Y ∈ Sp N P then n else 0) (fun Y hY => by
    by_cases h : Y ∈ Sp N P
    · simpa only [h, ite_true] using (special_one H N h).1
    · simpa only [h, ite_false, add_zero] using ordinary H N h hY)
    (fun Y hY => by rw [ite_eq_right ((mem_Fr N).1 hY).1])
  rw [hS] at h1
  simp only [mem_singleton, sum_ite_eq', mem_univ, ite_true] at h1
  have h2 := sum_val H (N := N) (f := val N w n 1 P) fun B hB => by
    by_cases h : Y₀ ∈ B
    · exact rowS H hS hB h cut
    · have hc : ∀ t, In3 N B t → np τ P t = 0 := fun t => clean_of fun Y hY => by
        rw [hS, mem_singleton] at hY; exact hY ▸ h
      rcases le_or_gt (RR N P B).card 4 with h4 | h4
      · exact Or.inr ⟨h4, val_all H zero_le_one (RR_pos H hB hc) h4⟩
      · exact Or.inl (row H hB (by norm_num) hc (Or.inr h4))
  simp only [val] at h2
  linarith

end

end FaceOverlap
