import FaceOverlap.Special

/-! The count when the points of `P` lie in at least two parts: Theorem 4 of
`lovasz/FACE_OVERLAP.md`. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K μ_add μ_mul μ_sum μ_le μ_nonneg μ_congr μ_card μ_pos np_pos np_add np_mono np_sum
  np_biUnion inc pairs PY mem_PY ct_eq card_PY PY_disj ct_le_sz UP mem_UP UP_eq card_UP np_UP wt_ge wt_odd)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m l : ℚ} {P : Finset V}

/-- The additional conditions of Theorem 4: the triples at `P` look the same from every point of `P`,
and there are enough of them. -/
structure Equal (τ : T → Finset V) (w n m : ℚ) (P : Finset V) : Prop where
  sym : ∀ t, ∀ i ∈ τ t, i ∈ P → ∀ k ∈ P, ∃ t', τ t' = insert k ((τ t).erase i)
  pair : ∀ i ∈ P, ∀ y ∉ P, P.card * (w * (univ.filter fun t => i ∈ τ t ∧ y ∈ τ t).card) ≤ n
  z1 : ∀ i ∈ P, n ≤ dg τ w i
  z2 : ∀ i ∈ P, 2 * n ^ 2 ≤ (P.card - 1) * (n - m) * dg τ w i
  z4 : 4 * n ≤ Z0 τ w P

/-- the inequality for a part with one point of `P`, `A = nκ` -/
lemma half_num {n A z Q g s : ℚ} (hn : 0 < n) (hz : n ≤ z) (hQ : 0 ≤ Q) (hQz : Q ≤ z) (hA : g * Q ≤ A)
    (hs : 0 ≤ s) (h : 2 * n ≤ (g - 1) * s * z) : 0 ≤ A * s / 2 - n + z - Q * (2 + s) / 2 := by
  have h1 : 0 ≤ z * ((g - 1) * s * Q / 2 + z - n - Q) := by
    nlinarith [mul_nonneg hQ (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 hQz) (sub_nonneg.2 hz)]
  have h2 := nonneg_of_mul_nonneg_right h1 (by linarith : 0 < z)
  nlinarith [mul_le_mul_of_nonneg_right hA hs]

section
variable (H : Sys τ w n m P) (E : Equal τ w n m P) {N : Normal τ}
include H

/-- the parts with points in `P`, if no triple at `P` has three parts -/
lemma special_half (E : Equal τ w n m P) (hno : ∀ t, 0 < np τ P t → (im N t).card ≠ 3) {Y : N.P} (hY : Y ∈ Sp N P) :
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n (1 / 2) P B Y + XX N w n P Y ≤ LL N w n Y := by
  have hn := H.hn
  have u0 : 0 ≤ ∑ B ∈ (big N).filter (fun B => Y ∈ B), uu N w P B Y := sum_nonneg fun B _ => uu_nonneg H N B Y
  have e0 : ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n (1 / 2) P B Y =
      1 / 2 * ∑ B ∈ (big N).filter (fun B => Y ∈ B), uu N w P B Y := by
    rw [mul_sum]; exact sum_congr rfl fun B _ => by rw [xx, ite_eq_left hY]
  obtain ⟨i, hiP, hi⟩ := mem_Sp.1 hY
  have hiY : i ∈ PY N Y ∩ P := mem_inter.2 ⟨(mem_PY N).2 hi, hiP⟩
  rcases (by have := card_pos.2 ⟨i, hiY⟩; omega : 2 ≤ (PY N Y ∩ P).card ∨ (PY N Y ∩ P).card = 1) with h2 | h2
  · refine le_trans ?_ ((special_one H N hY).2 h2)
    rw [e0, sum_congr rfl fun B _ => show xx N w n 1 P B Y = uu N w P B Y by rw [xx, ite_eq_left hY, one_mul]]
    linarith
  rw [e0]
  -- the triples at `i`
  let Q1 := μ w fun t => if ct N Y t = 2 ∧ i ∈ τ t then 1 else 0
  let I := μ w fun t => if ct N Y t = 3 ∧ i ∈ τ t then 1 else 0
  let Q2 := μ w fun t => if ct N Y t = 2 ∧ i ∉ τ t then 1 else 0
  have q1 : 0 ≤ Q1 := μ_nonneg H.wpos
  have q2 : 0 ≤ Q2 := μ_nonneg H.wpos
  have i0 : 0 ≤ I := μ_nonneg H.wpos
  have hYi : PY N Y ∩ P = {i} := (eq_singleton_iff_unique_mem.2 ⟨hiY, fun x hx => card_le_one.1 h2.le _ hx _ hiY⟩)
  have himem : ∀ t, i ∈ τ t → 0 < np τ P t := fun t h => np_pos.2 ⟨i, h, hiP⟩
  have hct : ∀ t, i ∈ τ t → 0 < ct N Y t := fun t h => (ct_pos N).2 ((mem_im N).2 ⟨i, h, hi⟩)
  have a1 : qq N w Y = Q1 + Q2 := by
    simp only [qq, Q1, Q2]; rw [← μ_add]
    exact μ_congr fun t => by by_cases h : i ∈ τ t <;> simp [h]
  have a2 : dg τ w i ≤ gg N w Y + Q1 + I := by
    simp only [dg, gg, Q1, I]; rw [← μ_add, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    by_cases h : i ∈ τ t
    · have b1 := hct t h
      have b2 := shape H N Y t
      have b3 := hno t (himem t h)
      simp only [h, and_true, ite_true]
      split_ifs <;> omega
    · simp [h]
  have a3 : Q1 + I ≤ dg τ w i := by
    simp only [dg, Q1, I]; rw [← μ_add]
    exact μ_le H.wpos fun t => by by_cases h : i ∈ τ t <;> simp [h]; split_ifs <;> omega
  -- incidences of the other points
  have npY : ∀ t, ct N Y t = np τ (PY N Y \ P) t + if i ∈ τ t then 1 else 0 := fun t => by
    rw [ct_eq, ← FaceAny.np_single, ← hYi, ← np_add (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have a4 : Q1 + 2 * Q2 + 2 * I + ∑ B ∈ (big N).filter (fun B => Y ∈ B), uu N w P B Y ≤
      n * (PY N Y \ P).card := by
    have h1 : ∑ x ∈ PY N Y \ P, dg τ w x ≤ n * (PY N Y \ P).card := by
      rw [mul_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x hx => H.deg_le x (mem_sdiff.1 hx).2
    refine le_trans ?_ h1
    rw [← sum_at N (fun B => uu_zero H N), Sys.sum_dg]
    simp only [uu, Q1, Q2, I]
    rw [← μ_sum, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add, ← μ_add, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    rw [sum_In3 H N (fun t => np τ (PY N Y \ P) t)]
    have b1 := shape H N Y t
    have b2 := npY t
    by_cases h : i ∈ τ t <;> simp only [h, and_true, not_true, not_false_eq_true, and_false, ite_true, ite_false] at b2 ⊢ <;>
      split_ifs <;> omega
  have a5 : P.card * (Q1 + 2 * I) ≤ n * (PY N Y \ P).card := by
    have b1 : Q1 + 2 * I ≤ ∑ y ∈ PY N Y \ P, w * (univ.filter fun t => i ∈ τ t ∧ y ∈ τ t).card := by
      have := pairs (τ := τ) (w := w) {i} (PY N Y \ P)
      rw [sum_singleton] at this
      rw [← this]
      simp only [Q1, I]
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
      refine μ_le H.wpos fun t => ?_
      rw [FaceAny.np_single]
      have b2 := npY t
      by_cases h : i ∈ τ t
      · simp only [h, and_true, ite_true] at b2 ⊢; split_ifs <;> omega
      · simp [h]
    refine (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg _)).trans ?_
    rw [mul_sum, mul_comm n, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => E.pair i hiP y (mem_sdiff.1 hy).2
  have a6 : ((PY N Y \ P).card : ℚ) + 1 = sz N Y := by
    have := card_sp H N (Y := Y); rw [h2] at this; exact_mod_cast this
  have x1 := (XX_q2 H N Y).1
  have x2 : FaceOverlap.q2 N w P Y ≤ Q2 := μ_le H.wpos fun t => by
    have : i ∈ τ t → 0 < np τ P t := himem t
    by_cases h : i ∈ τ t
    · have := this h
      rw [ite_eq_right fun h' => by omega]; exact Nat.zero_le _
    · simp only [h, not_false_eq_true, and_true]; split_ifs <;> omega
  obtain ⟨r0, r1, r2⟩ := r_bd hn H.m0 H.hm
  have hs : 0 ≤ 1 - m / (2 * n - m) := by nlinarith
  have hz1 := E.z1 i hiP
  have hz2 := E.z2 i hiP
  have hg : (1 : ℚ) ≤ P.card := by exact_mod_cast card_pos.2 ⟨i, hiP⟩
  have hz : 2 * n ≤ (P.card - 1) * (1 - m / (2 * n - m)) * dg τ w i := by
    have h1 : 0 ≤ (P.card - 1 : ℚ) * dg τ w i := mul_nonneg (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left r2 h1
    have h3 : n * (2 * n) ≤ n * ((P.card - 1) * (1 - m / (2 * n - m)) * dg τ w i) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have x3 := x1.trans (mul_le_mul_of_nonneg_left x2 r0)
  have e : n * ((PY N Y \ P).card + 1 - 2 : ℚ) = n * (PY N Y \ P).card - n := by ring
  rw [LL, ← a6, a1, e]
  generalize m / (2 * n - m) = r at *
  generalize ∑ B ∈ (big N).filter (fun B => Y ∈ B), uu N w P B Y = U at *
  have a7 : (P.card : ℚ) * Q1 ≤ n * (PY N Y \ P).card := by
    have : 0 ≤ (P.card : ℚ) * (2 * I) := mul_nonneg (by linarith) (by linarith)
    linarith
  have k := half_num (n := n) (by linarith) hz1 q1 (by linarith) a7 hs hz
  have hr1 : r ≤ 1 := by linarith
  generalize n * ((PY N Y \ P).card : ℚ) = A at *
  have k2 : (1 + r) * (2 * Q2) ≤ (1 + r) * (A - Q1 - 2 * I - U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k3 : 0 ≤ r * U := mul_nonneg r0 u0
  have k4 : 0 ≤ r * I := mul_nonneg r0 i0
  nlinarith

include E

/-- a block with a three-part triple at `P` contains all special parts -/
lemma all_special {B : Finset N.P} (hB : B ∈ big N) {t : T} (h : In3 N B t) (ht : 0 < np τ P t) :
    ∀ Y ∈ Sp N P, Y ∈ B := by
  intro Y hY
  obtain ⟨k, hkP, rfl⟩ := mem_Sp.1 hY
  obtain ⟨i, hi, hiP⟩ := np_pos.1 ht
  obtain ⟨t', ht'⟩ := E.sym t i hi hiP k hkP
  by_contra hk
  -- the three parts of the triple are different
  have hinj : Set.InjOn N.π (τ t : Set V) := card_image_iff.1 (by
    change (im N t).card = _; rw [h.1, H.card3])
  have hsub : ((τ t).erase i).image N.π ⊆ im N t := image_subset_image (erase_subset _ _)
  have hcard : (((τ t).erase i).image N.π).card = 2 := by
    rw [card_image_of_injOn (hinj.mono (by exact_mod_cast erase_subset _ _)), card_erase_of_mem hi, H.card3]
  have him : im N t' = insert (N.π k) (((τ t).erase i).image N.π) := by rw [im, ht', image_insert]
  have h3 : (im N t').card = 3 := by
    rw [him, card_insert_of_notMem fun h' => hk (h.2 (hsub h')), hcard]
  obtain ⟨C, hC, hc⟩ := exists_big H N h3
  obtain ⟨Y, hY, Y', hY', hne⟩ := one_lt_card.1 (by rw [hcard]; norm_num :
    1 < (((τ t).erase i).image N.π).card)
  have e : B = C := big_eq hB hC hne (h.2 (hsub hY)) (h.2 (hsub hY'))
    (hc.2 (by rw [him]; exact mem_insert_of_mem hY)) (hc.2 (by rw [him]; exact mem_insert_of_mem hY'))
  exact hk (e ▸ hc.2 (by rw [him]; exact mem_insert_self _ _))

/-- blocks without three-part triples at `P` are not negative -/
lemma clean_val (hl : 1 / 2 ≤ l) {B : Finset N.P} (hB : B ∈ big N) (hP : ∀ t, In3 N B t → np τ P t = 0) :
    0 ≤ val N w n l P B := by
  refine row H hB hl hP (Or.inr ?_)
  by_contra h
  have h1 := Z0_le H hB hP
  have h2 : ((RR N P B).card : ℚ) ≤ 4 := by exact_mod_cast (by omega : (RR N P B).card ≤ 4)
  have := E.z4; have := H.hm; have := H.m0
  nlinarith

/-- **No normal form with the points of `P` in several parts** (the count of Theorem 4). -/
theorem no_normal_many (hS : 2 ≤ (Sp N P).card) : False := by
  have hn := H.hn
  by_cases hno : ∃ t, 0 < np τ P t ∧ (im N t).card = 3
  · obtain ⟨t, ht, ht3⟩ := hno
    obtain ⟨Q, hQ, hq⟩ := exists_big H N ht3
    have hall := all_special H E hQ hq ht
    have h1 := account H N (xx N w n 1 P) (fun Y => if Y ∈ Sp N P then n else 0) (fun Y hY => by
      by_cases h : Y ∈ Sp N P
      · simpa only [h, ite_true] using (special_one H N h).1
      · simpa only [h, ite_false, add_zero] using ordinary H N h hY)
      (fun Y hY => by rw [ite_eq_right ((mem_Fr N).1 hY).1])
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at h1
    -- the other blocks
    have h2 : 0 ≤ ∑ B ∈ (big N).erase Q, val N w n 1 P B := sum_nonneg fun B hB => by
      obtain ⟨hne, hB⟩ := mem_erase.1 hB
      refine clean_val H E (by norm_num) hB fun t' h' => ?_
      by_contra h0
      have hall' := all_special H E hB h' (Nat.pos_of_ne_zero h0)
      obtain ⟨Y, hY, Y', hY', hn⟩ := one_lt_card.1 (by omega : 1 < (Sp N P).card)
      exact hne (big_eq hB hQ hn (hall' _ hY) (hall' _ hY') (hall _ hY) (hall _ hY'))
    have h3 : n * ((Sp N P).card - 2) ≤ val N w n 1 P Q := by
      have hsub : Sp N P ⊆ od N P Q := fun Y hY => mem_filter.2 ⟨hall Y hY, fun h => h.1 hY⟩
      have w1 := wt_ge Q.card
      have hNB := card_B (N := N) (P := P) (B := Q)
      have hc := card_sdiff_add_card_eq_card hsub
      have hNq : (Q.card : ℚ) = (sg N P Q).card + ((od N P Q \ Sp N P).card + (Sp N P).card) := by
        exact_mod_cast (by omega : Q.card = (sg N P Q).card + ((od N P Q \ Sp N P).card + (Sp N P).card))
      have v := val_eq H (N := N) (B := Q) (l := 1)
      have hC := CC_nonneg H (N := N) (B := Q)
      have v1 := card_nsmul_le_sum (od N P Q \ Sp N P) (xx N w n 1 P Q) (-2) fun Y hY =>
        xx_ge H zero_le_one (mem_sdiff.1 hY).1
      have v2 : 0 ≤ ∑ Y ∈ Sp N P, xx N w n 1 P Q Y := sum_nonneg fun Y hY => by
        rw [xx, ite_eq_left hY, one_mul]; exact uu_nonneg H N Q Y
      rw [← sum_sdiff hsub] at v
      rw [nsmul_eq_mul] at v1
      have hj : (0 : ℚ) ≤ (od N P Q \ Sp N P).card := Nat.cast_nonneg _
      nlinarith
    change _ + ∑ B ∈ big N, val N w n 1 P B ≤ _ at h1
    rw [← add_sum_erase _ _ hQ] at h1
    nlinarith
  · push Not at hno
    have h1 := account H N (xx N w n (1 / 2) P) (fun _ => 0) (fun Y hY => by
      rw [add_zero]
      by_cases h : Y ∈ Sp N P
      · exact special_half H E hno h
      · exact ordinary H N h hY) (fun _ _ => le_rfl)
    have h2 : 0 ≤ ∑ B ∈ big N, val N w n (1 / 2) P B := sum_nonneg fun B hB =>
      clean_val H E le_rfl hB fun t h => by
        by_contra h0
        exact hno t (Nat.pos_of_ne_zero h0) h.1
    rw [sum_const_zero] at h1
    change _ + ∑ B ∈ big N, val N w n (1 / 2) P B ≤ _ at h1
    linarith

end

/-- **Theorem 4** of `lovasz/FACE_OVERLAP.md`, for an abstract system. -/
theorem no_normal (H : Sys τ w n m P) (hP : P.card = 1 ∨ Equal τ w n m P)
    (cut : ∀ W : Finset V, Disjoint W P → 2 * n ≤ 3 * W.card → 2 * n ≤ 3 * (W ∪ P)ᶜ.card →
      11 / 5 * n ≤ K τ w W (W ∪ P)ᶜ) (N : Normal τ) : False := by
  have h0 : 0 < (Sp N P).card := by
    obtain ⟨t, ht⟩ := H.ex
    obtain ⟨x, -, hx⟩ := np_pos.1 ht
    exact card_pos.2 ⟨_, mem_Sp.2 ⟨x, hx, rfl⟩⟩
  rcases (by omega : (Sp N P).card = 1 ∨ 2 ≤ (Sp N P).card) with h | h
  · obtain ⟨Y₀, hY⟩ := card_eq_one.1 h
    exact no_normal_one H hY cut
  · rcases hP with hP | hP
    · have : (Sp N P).card ≤ P.card := card_image_le
      omega
    · exact no_normal_many H hP h

end FaceOverlap
