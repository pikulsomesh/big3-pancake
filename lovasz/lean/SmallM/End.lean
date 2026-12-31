import SmallM.Small
import PathTheorem.Contract
import Sparse.End

/-! The end of the count of `SMALL_M.md` (section 8): the free hexagons contain a tree that joins all
bags. -/

namespace SmallM

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Sparse
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v : ℕ}

lemma cr_rest {A : Finset V} (hA : ∀ x ∈ A, x ∉ Z) : cr τ Z (rest Z A) = cr τ Z A := by
  rw [cr, cr]; congr 1; ext t
  simp only [mem_filter, mem_univ, true_and, rest]
  constructor
  · rintro ⟨⟨x, hx, h1, h2⟩, y, hy, h3, h4⟩
    exact ⟨⟨y, hy, by by_contra h; exact h3 ⟨h, h4⟩⟩, x, hx, h1, h2⟩
  · rintro ⟨⟨x, hx, h1⟩, y, hy, h3, h4⟩
    exact ⟨⟨y, hy, h3, h4⟩, x, hx, fun h => h.1 h1, hA x h1⟩

/-- **The last step for `|bc| = 5`.** `R` is the set of all bags that are neither special nor in `A`, `Q` two of them. The triples
at the other bags of `R` have at most two bags in `A` together. Then `R` has at least 11 points. -/
lemma last_five {N₀ : ℕ} (H : SysM τ w Z 5 v N₀) {A R Q : Finset V} {S : Finset T} (hR : ∀ x, x ∈ R ↔ x ∉ A ∧ x ∉ Z) (hAZ : ∀ x ∈ A, x ∉ Z)
    (hQ : Q ⊆ R) (hQ2 : Q.card = 2) (hS : S.card = 4) (hSu : ∀ t ∈ S, ∃ z ∈ τ t, z ∈ Z)
    (hS1 : ∀ x, x ∉ Z → (S.filter fun t => x ∈ τ t).card ≤ 1)
    (hc : ∑ t, (if t ∈ S ∨ ∃ x ∈ τ t, x ∈ R \ Q then (A.filter fun x => x ∈ τ t).card else 0) ≤ 2) : 11 ≤ ww w R := by
  by_contra hw
  have hRZ : ∀ x ∈ R, x ∉ Z := fun x hx => ((hR x).1 hx).2
  -- the bags of a triple
  have tri3 : ∀ t, (A.filter fun x => x ∈ τ t).card + (R.filter fun x => x ∈ τ t).card + zt τ Z t = 3 := by
    intro t
    have e1 : zt τ Z t = ((τ t).filter fun x => x ∈ Z).card := by
      unfold zt; split_ifs with h
      · obtain ⟨z, h1, h2⟩ := h
        symm; refine card_eq_one.2 ⟨z, ?_⟩
        ext y; simp only [mem_filter, mem_singleton]
        exact ⟨fun h => H.Z1 t y h.1 z h1 h.2 h2, fun h => h ▸ ⟨h1, h2⟩⟩
      · symm; rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx hz => h ⟨x, hx, hz⟩
    have e2 : (A.filter fun x => x ∈ τ t) = ((τ t).filter fun x => x ∉ Z).filter fun x => x ∈ A := by
      ext x; simp only [mem_filter]; exact ⟨fun h => ⟨⟨h.2, hAZ x h.1⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
    have e3 : (R.filter fun x => x ∈ τ t) = ((τ t).filter fun x => x ∉ Z).filter fun x => ¬ x ∈ A := by
      ext x; simp only [mem_filter, hR]; tauto
    rw [e1, e2, e3, card_filter_add_card_filter_not, add_comm, card_filter_add_card_filter_not, H.card3]
  set W := R \ Q with hW
  have hWR : W ⊆ R := sdiff_subset
  have cW : W.card + 2 = R.card := by rw [hW, ← hQ2]; exact card_sdiff_add_card_eq_card hQ
  have w1 : ∀ x, 1 ≤ w x := fun x => by rcases H.w12 x with h | h <;> omega
  have hcard : R.card ≤ ww w R := by rw [card_eq_sum_ones]; exact sum_le_sum fun x _ => w1 x
  -- at least four bags
  have h4 : 6 ≤ R.card := by
    have a1 : ∑ t ∈ S, (R.filter fun x => x ∈ τ t).card ≤ R.card := by
      simp only [card_filter]
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ 1 fun x hx => ?_).trans (by simp)
      rw [← card_filter]; exact hS1 x (hRZ x hx)
    have a2 : ∑ t ∈ S, (A.filter fun x => x ∈ τ t).card ≤ 2 := by
      refine le_trans ?_ hc
      refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset (subset_univ S))
      rw [ite_eq_left (Or.inl ht)]
    have a3 : ∑ t ∈ S, 2 ≤ ∑ t ∈ S, ((A.filter fun x => x ∈ τ t).card + (R.filter fun x => x ∈ τ t).card) := by
      refine sum_le_sum fun t ht => ?_
      have := tri3 t
      rw [zt, ite_eq_left (hSu t ht)] at this; omega
    rw [sum_const, hS, smul_eq_mul, sum_add_distrib] at a3
    omega
  -- the neighbours of one bag
  have h5 : ∀ x ∈ W, 2 * dg τ x ≤ 2 + (R.card - 1) + cz τ Z x := by
    intro x hx
    have hxR := hWR hx
    have a1 : ∑ t, (if x ∈ τ t then (A.filter fun x => x ∈ τ t).card else 0) ≤ 2 := by
      refine le_trans (sum_le_sum fun t _ => ?_) hc
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (Or.inr ⟨x, h1, hx⟩) h2
      · exact Nat.zero_le _
      · exact le_rfl
    have a2 : ∑ t, (if x ∈ τ t then ((R.erase x).filter fun y => y ∈ τ t).card else 0) ≤ R.card - 1 := by
      have : ∑ t, (if x ∈ τ t then ((R.erase x).filter fun y => y ∈ τ t).card else 0) =
          ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        by_cases h : x ∈ τ t <;> simp [h]
      rw [this, ← card_erase_of_mem hxR, card_eq_sum_ones]
      exact sum_le_sum fun y hy => H.cod x y (hRZ x hxR) (hRZ y (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
    have a3 : cz τ Z x = ∑ t, if x ∈ τ t then zt τ Z t else 0 := by
      rw [cz, card_filter]; refine sum_congr rfl fun t _ => ?_
      unfold zt; by_cases h1 : x ∈ τ t <;> simp [h1]
    have a4 : 2 * dg τ x ≤ ∑ t, ((if x ∈ τ t then (A.filter fun x => x ∈ τ t).card else 0) +
        (if x ∈ τ t then ((R.erase x).filter fun y => y ∈ τ t).card else 0) + if x ∈ τ t then zt τ Z t else 0) := by
      rw [dg, card_filter, mul_sum]
      refine sum_le_sum fun t _ => ?_
      by_cases h : x ∈ τ t
      · simp only [h, ite_true]
        have b1 : ((R.erase x).filter fun y => y ∈ τ t).card + 1 = (R.filter fun y => y ∈ τ t).card := by
          rw [filter_erase]; exact card_erase_add_one (mem_filter.2 ⟨hxR, h⟩)
        have := tri3 t; omega
      · simp [h]
    rw [sum_add_distrib, sum_add_distrib, ← a3] at a4
    omega
  have h6 : ∀ x ∈ W, w x = 1 ∧ 7 ≤ R.card ∧ 16 + cz τ Z x ≤ 4 * dg τ x := by
    intro x hx
    have a1 := h5 x hx
    have hz := hRZ x (hWR hx)
    have a2 := H.cz2 x hz
    rcases H.w12 x with h | h
    · refine ⟨h, ?_⟩
      rcases H.deg1 x hz h with h' | h'
      · omega
      · have := H.bad2 x hz h h'; omega
    · have := H.deg2 x hz h; omega
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (show 0 < W.card by omega)
  have h7 := (h6 x₀ hx₀).2.1
  -- the number of triples inside
  have h8 : 16 * W.card ≤ 6 * xx τ R + 8 := by
    have a1 : 16 * W.card + ∑ x ∈ W, cz τ Z x ≤ 4 * ∑ x ∈ W, dg τ x := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun x hx => (h6 x hx).2.2
    have a2 : ∑ x ∈ W, dg τ x = ∑ t, (W.filter fun x => x ∈ τ t).card := sum_dg' W
    have a3 : ∑ x ∈ W, cz τ Z x = ∑ t, (W.filter fun x => x ∈ τ t).card * zt τ Z t := by
      have : ∀ x, cz τ Z x = ∑ t, if x ∈ τ t then zt τ Z t else 0 := fun x => by
        rw [cz, card_filter]; refine sum_congr rfl fun t _ => ?_
        unfold zt; by_cases h1 : x ∈ τ t <;> simp [h1]
      simp only [this]; rw [swap]; simp only [sum_const, smul_eq_mul]
    have a4 : ∑ t, 4 * (W.filter fun x => x ∈ τ t).card ≤ ∑ t, (6 * ((R.filter fun x => x ∈ τ t).card - 1) +
        4 * (if t ∈ S ∨ ∃ x ∈ τ t, x ∈ W then (A.filter fun x => x ∈ τ t).card else 0) +
          (W.filter fun x => x ∈ τ t).card * zt τ Z t) := by
      refine sum_le_sum fun t _ => ?_
      have b1 := tri3 t
      have b2 : (W.filter fun x => x ∈ τ t).card ≤ (R.filter fun x => x ∈ τ t).card := card_le_card (filter_subset_filter _ hWR)
      have b3 : zt τ Z t ≤ 1 := by unfold zt; split_ifs <;> omega
      rcases Nat.eq_zero_or_pos (W.filter fun x => x ∈ τ t).card with h | h
      · rw [h]; exact Nat.zero_le _
      obtain ⟨x, hx⟩ := card_pos.1 h
      rw [ite_eq_left (Or.inr ⟨x, (mem_filter.1 hx).2, (mem_filter.1 hx).1⟩)]
      rcases (by omega : zt τ Z t = 0 ∨ zt τ Z t = 1) with h' | h' <;> rw [h'] at b1 ⊢ <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← a3, ← a2] at a4
    change _ ≤ 6 * xx τ R + _ + _ at a4
    omega
  have h9 := H.dens R hRZ
  have h10 : ww w R ≤ W.card + 4 := by
    have a1 : ww w W + ww w Q = ww w R := sum_sdiff hQ
    have a2 : ww w W = W.card := by rw [ww, card_eq_sum_ones]; exact sum_congr rfl fun x hx => (h6 x hx).1
    have a3 : ww w Q ≤ 4 := (sum_le_card_nsmul _ _ 2 fun x _ => by rcases H.w12 x with h | h <;> omega).trans (by rw [hQ2]; norm_num)
    omega
  have h11 : Xs 5 (ww w R) ≤ (5 * ww w R - 10) / 3 := by
    have hb : bn 5 = 40 := rfl
    unfold Xs; rw [ite_eq_left ⟨by omega, by omega, by omega⟩]; exact min_le_right _ _
  omega

section
variable (H : SysM τ w Z m v (Nm m)) (N : Normal τ) (h7 : 5 ≤ m) (h20 : m ≤ 20)
include H h7 h20

/-- **(4)** -/
lemma total : ((m : ℚ) - 1) * (3 - (univ.filter fun Y : N.P => (Fz N Z Y).card = 1).card) ≤
    ∑ B ∈ big N, (need B.card * (m - 1) - ∑ Y ∈ B, pay N Z m B Y) := by
  obtain ⟨hm1, hm⟩ := m1 H h7 h20
  set σ := (univ.filter fun Y : N.P => (Fz N Z Y).card = 1).card with hσ
  have e1 : ∑ B ∈ big N, ∑ Y ∈ B, pay N Z m B Y =
      ∑ Y : N.P, ∑ B ∈ (big N).filter (fun B => Y ∈ B), pay N Z m B Y := by
    refine sum_comm' fun B Y => ?_
    simp only [mem_filter, mem_univ, and_true]
  have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (rr N Y : ℚ) := by
    have : ∑ B ∈ big N, B.card = ∑ Y : N.P, rr N Y := by
      simp only [rr, card_eq_sum_ones]
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    exact_mod_cast this
  have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
  have e4 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by exact_mod_cast sum_l_le H.card3 N
  have e5 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card := sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have e6 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset N.P)) => part_pay H N h7 h20 Y
  rw [← e1] at e6
  have ed : ∑ Y : N.P, dl N Z Y = (σ : ℚ) := by rw [hσ, card_filter]; push_cast; rfl
  have e7 : ∑ Y : N.P, (((m : ℚ) - 1) * ((sz N Y : ℚ) - 2 + rr N Y) + cL N Y - cQ N Y + (m - 1) * dl N Z Y) =
      (m - 1) * (∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P + ∑ Y : N.P, (rr N Y : ℚ)) +
        ∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ) + (m - 1) * σ := by
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ed, sum_add_distrib,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
  rw [e7, e3, ← e2] at e6
  have e8 : ∑ B ∈ big N, need B.card * ((m : ℚ) - 1) = (m - 1) * (∑ B ∈ big N, (B.card : ℚ) - ∑ B ∈ big N, (wt B.card : ℚ)) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [need_eq (by have := (mem_filter.1 hB).2; omega)]; ring
  rw [sum_sub_distrib, e8]
  have := mul_le_mul_of_nonneg_left e5 (by linarith : (0 : ℚ) ≤ m - 1)
  nlinarith

set_option maxHeartbeats 2000000 in
include N in
/-- **There is no normal form.** -/
theorem no_normal : False := by
  obtain ⟨hm1, hm⟩ := m1 H h7 h20
  set I : Finset N.P → ℚ := fun B => ∑ Y ∈ B, pay N Z m B Y with hI
  set σ := (univ.filter fun Y : N.P => (Fz N Z Y).card = 1).card with hσ
  have hσ2 : σ ≤ 2 := by
    refine le_trans ?_ H.Z2
    refine (card_le_card (t := Z.image N.π) fun Y hY => ?_).trans card_image_le
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < (Fz N Z Y).card by rw [(mem_filter.1 hY).2]; omega)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    exact mem_image.2 ⟨z, h2, h1⟩
  have hσ2' : (σ : ℚ) ≤ 2 := by exact_mod_cast hσ2
  have htot := total H N h7 h20
  -- bad blocks
  have bad : ∀ B ∈ big N, I B < need B.card * (m - 1) →
      cr τ Z (AA N Z B) < 8 * (m - 1) ∧ v < 2 * ww w (AA N Z B) := by
    intro B hB h
    have h1 : cr τ Z (AA N Z B) < 8 * (m - 1) := by
      by_contra hc
      exact absurd (large N H h7 h20 hB (not_lt.1 hc)) (not_le.2 h)
    refine ⟨h1, ?_⟩
    by_contra h3
    have h2 : Nm m < ww w (AA N Z B) := by
      by_contra hc
      exact absurd (small H N h7 h20 hB (not_lt.1 hc)) (not_le.2 h)
    exact absurd (H.key _ (fun x hx => AA_Z N hx) h2 (not_lt.1 h3)) (not_le.2 h1)
  obtain ⟨B, hB, hbad⟩ : ∃ B ∈ big N, I B < need B.card * (m - 1) := by
    by_contra h
    push Not at h
    have : ∑ B ∈ big N, (need B.card * ((m : ℚ) - 1) - I B) ≤ 0 :=
      sum_nonpos fun B hB => by linarith [h B hB]
    nlinarith
  have wle : ∀ S : Finset V, (∀ x ∈ S, x ∉ Z) → ww w S + 3 ≤ v := fun S hS =>
    (Nat.add_le_add_right (sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, hS x hx⟩) 3).trans H.tot
  have only : ∀ C ∈ big N, C ≠ B → need C.card * ((m : ℚ) - 1) - I C ≤ 0 := by
    intro C hC hne
    by_contra h
    have h1 := (bad B hB hbad).2
    have h2 := (bad C hC (by linarith)).2
    have h3 : ww w (AA N Z B ∩ AA N Z C) ≤ 2 := by
      have : (AA N Z B ∩ AA N Z C).card ≤ 1 := by
        rw [← card_image_of_injOn (f := N.π) fun x hx y hy h => AA_inj N (mem_inter.1 hx).1 (mem_inter.1 hy).1 h]
        refine (card_le_card fun Y hY => ?_).trans (N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne.symm)
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hY
        exact mem_inter.2 ⟨((mem_AA N).1 (mem_inter.1 hx).1).1, ((mem_AA N).1 (mem_inter.1 hx).2).1⟩
      refine (sum_le_card_nsmul _ _ 2 fun x _ => by rcases H.w12 x with h | h <;> omega).trans ?_
      rw [smul_eq_mul]; omega
    have h4 : ww w (AA N Z B ∪ AA N Z C) + ww w (AA N Z B ∩ AA N Z C) = ww w (AA N Z B) + ww w (AA N Z C) :=
      sum_union_inter
    have h5 := wle (AA N Z B ∪ AA N Z C) fun x hx => (mem_union.1 hx).elim (AA_Z N) (AA_Z N)
    omega
  have hI1 : I B ≤ (need B.card - 3 + σ) * (m - 1) := by
    have h8 : ((m : ℚ) - 1) * (3 - σ) ≤ need B.card * (m - 1) - I B := by
      refine htot.trans ?_
      rw [← add_sum_erase _ _ hB]
      have := sum_nonpos fun C hC => only C (mem_of_mem_erase hC) (ne_of_mem_erase hC)
      linarith
    linarith
  -- the rest
  set A := AA N Z B with hA
  have hAZ : ∀ x ∈ A, x ∉ Z := fun x hx => AA_Z N hx
  set R := rest Z A with hR
  have hRZ : ∀ x ∈ R, x ∉ Z := fun x hx => (mem_filter.1 hx).2.2
  have hRA : ∀ x ∈ R, x ∉ A := fun x hx => (mem_filter.1 hx).2.1
  obtain ⟨b1, b2⟩ : cr τ Z A < 8 * (m - 1) ∧ v < 2 * ww w A := bad B hB hbad
  have hcrR : cr τ Z R = cr τ Z A := cr_rest hAZ
  have hRn : ww w R ≤ Nm m := by
    have h1 : ww w (A ∪ R) = ww w A + ww w R := sum_union (disjoint_left.2 fun x hx hx' => hRA x hx' hx)
    have h2 := wle (A ∪ R) fun x hx => (mem_union.1 hx).elim (hAZ x) (hRZ x)
    by_contra h
    have h3 := H.key R hRZ (not_le.1 h) (by omega)
    omega
  have hN36 : Nm m ≤ 40 := by unfold Nm bn; split_ifs <;> omega
  have hcrge := cr_ge H h7 hRZ
  rw [hcrR] at hcrge
  have hP4 : 1 ≤ ww w R → 1 ≤ 4 * cr τ Z A ∧ (3 ≤ ww w R → 8 * (m - 1) + 1 ≤ 4 * cr τ Z A) ∧
      (2 * (m - 1) - 2 ≤ ww w R → (m ≤ 5 → 11 ≤ ww w R) → 16 * (m - 1) + 9 ≤ 4 * cr τ Z A) := fun h1 => by
    obtain ⟨p1, p2, p3⟩ := P4 m (mem_range.2 (by omega)) (ww w R) (mem_range.2 (by omega)) h7 hRn h1
    rw [← hcrR]
    exact ⟨cr_fge H h7 hRZ p1, fun h => cr_fge H h7 hRZ (p2 h), fun h h' => cr_fge H h7 hRZ (p3 h h')⟩
  have hcard : R.card ≤ ww w R := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun x _ => by rcases H.w12 x with h | h <;> omega
  -- a triple with a special bag
  have two : ∀ t, ∀ z ∈ τ t, z ∈ Z → (A.filter fun x => x ∈ τ t).card + (R.filter fun x => x ∈ τ t).card = 2 := by
    intro t z hz hzZ
    rw [← card_union_of_disjoint (disjoint_left.2 fun x hx hx' => hRA x (mem_filter.1 hx').1 (mem_filter.1 hx).1)]
    have : (A.filter fun x => x ∈ τ t) ∪ (R.filter fun x => x ∈ τ t) = (τ t).erase z := by
      ext x; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨fun h => hAZ x h1 (by rw [h]; exact hzZ), h2⟩
        · exact ⟨fun h => hRZ x h1 (by rw [h]; exact hzZ), h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x ∈ A
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨mem_filter.2 ⟨mem_univ _, hx, fun h => h1 (H.Z1 t x h2 z hz h hzZ)⟩, h2⟩
    rw [this, card_erase_of_mem hz, H.card3]
  have hco : co N Z B = ∑ t, if In3 N B t then 0 else (A.filter fun x => x ∈ τ t).card := by
    have : co N Z B = ∑ t, (A.filter fun x => x ∈ τ t ∧ ¬ In3 N B t).card := by
      simp only [co, card_filter]; exact sum_comm
    rw [this]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h <;> simp [h]
  have hC := CC_ge N H h7 B
  have hC0 := CC_nonneg N H h7 (B := B)
  have hIs : I B = CC N Z m B + ∑ Y ∈ JJ N Z B, pay N Z m B Y := pay_split N B
  have spJ : ∀ t, In3 N B t → ∀ z ∈ τ t, z ∈ Z → N.π z ∈ JJ N Z B := fun t ht z hz hzZ =>
    mem_filter.2 ⟨ht.2 (mem_image_of_mem _ hz), fun h => ((pur_iff N).1 h).1 ⟨z, hzZ, rfl⟩⟩
  obtain ⟨S, hS, ⟨u₀, hu, hSu⟩, hS1, t₀, ht₀, z₀, hz₀, hz₀Z⟩ := H.ZU
  have hSR : ∑ t ∈ S, (R.filter fun x => x ∈ τ t).card ≤ R.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 fun x hx => ?_).trans (by simp)
    rw [← card_filter]; exact hS1 x (hRZ x hx)
  have hn2 := (need_le B.card).2
  by_cases hj2 : 2 ≤ (JJ N Z B).card
  · have h1 : (JJ N Z B).card * ((m : ℚ) - 2) ≤ ∑ Y ∈ JJ N Z B, pay N Z m B Y := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun Y hY => (pay_ge N H h7 h20 hB hY).1
    have h2 : (2 : ℚ) ≤ (JJ N Z B).card := by exact_mod_cast hj2
    nlinarith
  rcases (by omega : (JJ N Z B).card = 0 ∨ (JJ N Z B).card = 1) with hj | hj
  · -- no other part
    have hJ := card_eq_zero.1 hj
    rw [hJ, sum_empty, add_zero] at hIs
    have hco2 : co N Z B ≤ 2 * (m - 1) := by
      have : (co N Z B : ℚ) ≤ (2 * (m - 1) : ℕ) := by push_cast; rw [hm1]; nlinarith
      exact_mod_cast this
    have nz : ∀ t, ∀ z ∈ τ t, z ∈ Z → ¬ In3 N B t := fun t z hz hzZ h => by
      have := spJ t h z hz hzZ; rw [hJ] at this; exact notMem_empty _ this
    have nr : ∀ t, ∀ x ∈ τ t, x ∈ R → ¬ In3 N B t := fun t x hx hxR h => by
      have h1 := h.2 (mem_image_of_mem _ hx)
      by_cases hp : Pur N Z (N.π x)
      · exact hRA x hxR ((mem_AA N).2 ⟨h1, hp⟩)
      · have : N.π x ∈ JJ N Z B := mem_filter.2 ⟨h1, hp⟩
        rw [hJ] at this; exact notMem_empty _ this
    -- the hexagons at `U_j`
    have h1 : cr τ Z A + ∑ t ∈ S, (2 - 2 * (R.filter fun x => x ∈ τ t).card) ≤ co N Z B := by
      rw [hco, cr, card_filter, ← sum_filter_add_sum_filter_not univ (fun t => t ∈ S), filter_mem_eq_inter, univ_inter]
      rw [← sum_filter_add_sum_filter_not univ (fun t => t ∈ S) (fun t => if In3 N B t then 0 else _), filter_mem_eq_inter,
        univ_inter]
      have cross : ∀ t, (if (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z then 1 else 0) ≤
          if In3 N B t then 0 else (A.filter fun x => x ∈ τ t).card := fun t => by
        split_ifs with h1 h2 h2
        · obtain ⟨-, x, hx, hxA, hxZ⟩ := h1
          exact absurd h2 (nr t x hx (mem_filter.2 ⟨mem_univ _, hxA, hxZ⟩))
        · obtain ⟨⟨x, hx, hxA⟩, -⟩ := h1
          exact card_pos.2 ⟨x, mem_filter.2 ⟨hxA, hx⟩⟩
        · exact le_rfl
        · exact Nat.zero_le _
      rw [add_right_comm, ← sum_add_distrib]
      refine Nat.add_le_add (sum_le_sum fun t ht => ?_) (sum_le_sum fun t _ => cross t)
      have h3 := two t u₀ (hSu t ht) hu
      by_cases h4 : (R.filter fun x => x ∈ τ t).card = 0
      · have h5 : ¬ ((∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) := by
          rintro ⟨-, x, hx, hxA, hxZ⟩
          rw [card_eq_zero, filter_eq_empty_iff] at h4
          exact h4 (mem_filter.2 ⟨mem_univ _, hxA, hxZ⟩) hx
        rw [ite_eq_right h5, ite_eq_right (nz t u₀ (hSu t ht) hu), h4]; omega
      · have := cross t; omega
    have h2 : 2 * (m - 1) ≤ ∑ t ∈ S, (2 - 2 * (R.filter fun x => x ∈ τ t).card) + 2 * R.card := by
      have : ∑ t ∈ S, 2 ≤ ∑ t ∈ S, ((2 - 2 * (R.filter fun x => x ∈ τ t).card) + 2 * (R.filter fun x => x ∈ τ t).card) :=
        sum_le_sum fun t _ => by omega
      rw [sum_const, hS, smul_eq_mul, sum_add_distrib, ← mul_sum] at this
      omega
    have x1 : Xs m 1 = 0 := Nat.le_zero.1 ((Xs_le m 1).trans (by decide +kernel))
    have x2 : Xs m 2 ≤ 1 := (Xs_le m 2).trans (by decide +kernel)
    rcases (by omega : ww w R = 0 ∨ ww w R = 1 ∨ ww w R = 2 ∨ 3 ≤ ww w R) with h | h | h | h
    · -- nothing is left: one more hexagon
      have hR0 : R = ∅ := card_eq_zero.1 (by omega)
      have h3 : ∑ t ∈ insert t₀ S, 2 ≤ co N Z B := by
        rw [hco]
        refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset (subset_univ _))
        obtain ⟨z, hz, hzZ⟩ : ∃ z ∈ τ t, z ∈ Z := by
          rcases mem_insert.1 ht with rfl | ht
          · exact ⟨z₀, hz₀, hz₀Z⟩
          · exact ⟨u₀, hSu t ht, hu⟩
        have h4 := two t z hz hzZ
        rw [hR0, filter_empty, card_empty] at h4
        rw [ite_eq_right (nz t z hz hzZ)]; omega
      rw [sum_const, card_insert_of_notMem ht₀, hS, smul_eq_mul] at h3
      omega
    · rw [h, x1] at hcrge; omega
    · rw [h] at hcrge; omega
    · have := (hP4 (by omega)).2.1 h; omega
  · -- one other part
    obtain ⟨Y, hY⟩ := card_eq_one.1 hj
    have hYm : Y ∈ JJ N Z B := by rw [hY]; exact mem_singleton_self Y
    rw [hY, sum_singleton] at hIs
    have hpay := pay_ge N H h7 h20 hB hYm
    have hσeq : σ = 2 := by
      by_contra hc
      have : (σ : ℚ) ≤ 1 := by exact_mod_cast (by omega : σ ≤ 1)
      have := hpay.1
      nlinarith
    have hσeq' : (σ : ℚ) = 2 := by exact_mod_cast hσeq
    have hI2 : CC N Z m B + pay N Z m B Y ≤ m - 1 := by rw [← hIs]; nlinarith
    -- another special part
    have oth : ∃ z ∈ Z, N.π z ≠ Y := by
      obtain ⟨Y1, Y2, hne, he⟩ := card_eq_two.1 (hσ.symm.trans hσeq)
      have : ∀ Y', Y' ∈ univ.filter (fun Y : N.P => (Fz N Z Y).card = 1) → ∃ z ∈ Z, N.π z = Y' := fun Y' h => by
        obtain ⟨z, hz⟩ := card_pos.1 (show 0 < (Fz N Z Y').card by rw [(mem_filter.1 h).2]; omega)
        exact ⟨z, (mem_filter.1 hz).2.2, (mem_filter.1 hz).2.1⟩
      obtain ⟨z1, a1, a2⟩ := this Y1 (by rw [he]; simp)
      obtain ⟨z2, a3, a4⟩ := this Y2 (by rw [he]; simp)
      by_cases h : N.π z1 = Y
      · exact ⟨z2, a3, fun h' => hne (by rw [← a2, ← a4, h, h'])⟩
      · exact ⟨z1, a1, h⟩
    have hcr := cr_le N H (B := B)
    rw [hY, sum_singleton] at hcr
    change cr τ Z A ≤ _ at hcr
    rcases hpay.2 with h2 | h2
    · -- a part with two bags
      obtain ⟨q1, q2⟩ := cQ_le N H h7 h20 h2.1 h2.2.le
      rw [pay_two N H h7 h20 h2.1 h2.2] at hI2
      have q1' : (cQ N Y : ℚ) ≤ 1 := by exact_mod_cast q1
      have hco2 : co N Z B ≤ 2 := by
        have : (co N Z B : ℚ) ≤ 2 := by linarith
        exact_mod_cast this
      have h3 : ∑ t ∈ S, (A.filter fun x => x ∈ τ t).card ≤ co N Z B := by
        rw [hco]
        refine le_trans (sum_le_sum fun t ht => ?_) (sum_le_sum_of_subset (subset_univ _))
        rw [ite_eq_right]
        intro h
        have := spJ t h u₀ (hSu t ht) hu
        rw [hY, mem_singleton] at this
        exact h2.1 ⟨u₀, hu, this⟩
      have h4 : 2 * (m - 1) = ∑ t ∈ S, (A.filter fun x => x ∈ τ t).card + ∑ t ∈ S, (R.filter fun x => x ∈ τ t).card := by
        rw [← sum_add_distrib, sum_congr rfl fun t ht => two t u₀ (hSu t ht) hu, sum_const, hS, smul_eq_mul]; ring
      have h11 : m ≤ 5 → 11 ≤ ww w R := fun h5 => by
        obtain rfl : m = 5 := by omega
        have hYs : ¬ ∃ z ∈ Z, N.π z = Y := h2.1
        refine last_five H (A := A) (R := R) (Q := Fw N Z Y) (S := S) (fun x => by simp [hR, rest]) hAZ (fun x hx => ?_) ?_ hS
          (fun t ht => ⟨u₀, hSu t ht, hu⟩) hS1 (le_trans (sum_le_sum fun t _ => ?_) (hco.symm.le.trans hco2))
        · obtain ⟨-, x1, x2⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨mem_univ _, fun hxA => ?_, x2⟩
          have := ((pur_iff N).1 ((mem_AA N).1 hxA).2).2
          rw [x1] at this; omega
        · rw [← h2.2, sz_split N (Z := Z), Fz_empty N h2.1, card_empty, add_zero]
        · split_ifs with h1 h3 h3
          · exfalso
            rcases h1 with h1 | ⟨x, hx, hx'⟩
            · have := spJ t h3 u₀ (hSu t h1) hu
              rw [hY, mem_singleton] at this
              exact h2.1 ⟨u₀, hu, this⟩
            · obtain ⟨x1, x2⟩ := mem_sdiff.1 hx'
              have x3 := h3.2 (mem_image_of_mem N.π hx)
              have x4 : N.π x ∈ JJ N Z B := mem_filter.2 ⟨x3, fun hp => hRA x x1 ((mem_AA N).2 ⟨x3, hp⟩)⟩
              rw [hY, mem_singleton] at x4
              exact x2 (mem_filter.2 ⟨mem_univ _, x4, hRZ x x1⟩)
          · exact le_rfl
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      have h5 := (hP4 (by omega)).2.2 (by omega) h11
      have h6 := tw_le N Z hB Y
      omega
    · obtain ⟨s, s1, s0, -, -, -, s2⟩ := pay_large N H h7 h20 hB h2
      rw [s1] at hI2
      have hs0 : s = 0 := by linarith
      have hco0 : co N Z B = 0 := by
        have : (co N Z B : ℚ) ≤ 0 := by linarith
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      rw [s2 hs0, hco0] at hcr
      have hR0 : R = ∅ := card_eq_zero.1 (by
        by_contra hc
        have := (hP4 (by omega)).1; omega)
      obtain ⟨z, hzZ, hz⟩ := oth
      obtain ⟨t, ht⟩ := H.Zpos z hzZ
      have h4 := two t z ht hzZ
      rw [hR0, filter_empty, card_empty] at h4
      have h5 : In3 N B t := by
        by_contra hc
        have := single_le_sum (f := fun t => if In3 N B t then 0 else (A.filter fun x => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) (mem_univ t)
        rw [← hco, hco0] at this
        simp only [hc, ite_false] at this
        omega
      have h6 := spJ t h5 z ht hzZ
      rw [hY, mem_singleton] at h6
      exact hz h6

omit N in
/-- **The tree.** -/
theorem SysM.exists_forest (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normal H N h7 h20

end

end SmallM
