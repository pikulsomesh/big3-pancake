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

section
variable (H : SysM τ w Z m v (Nm m)) (N : Normal τ) (h7 : 6 ≤ m) (h20 : m ≤ 20)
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
  have hN36 : Nm m ≤ 36 := by unfold Nm; split_ifs <;> omega
  have hcrge := cr_ge H h7 hRZ
  rw [hcrR] at hcrge
  have hP4 : 1 ≤ ww w R → 1 ≤ 4 * cr τ Z A ∧ (3 ≤ ww w R → 8 * (m - 1) + 1 ≤ 4 * cr τ Z A) ∧
      (2 * (m - 1) - 2 ≤ ww w R → 16 * (m - 1) + 9 ≤ 4 * cr τ Z A) := fun h1 => by
    obtain ⟨p1, p2, p3⟩ := P4 m (mem_range.2 (by omega)) (ww w R) (mem_range.2 (by omega)) h7 hRn h1
    rw [← hcrR]
    exact ⟨cr_fge H h7 hRZ p1, fun h => cr_fge H h7 hRZ (p2 h), fun h => cr_fge H h7 hRZ (p3 h)⟩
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
      have h5 := (hP4 (by omega)).2.2 (by omega)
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
