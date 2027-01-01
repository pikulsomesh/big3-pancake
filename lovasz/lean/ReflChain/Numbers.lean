import ReflChain.Bags

/-! The numbers of the huge parts, if the lines through the points of a small set `J` are kept. -/

namespace ReflChain

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp)
open OddOrders (tt sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open ReflBlow.Odd (Hg Z0 keep gN ShN wP)
open Classical

/-- Huge parts are huge. -/
lemma units_h {M x j : ℚ} (hM : 60000 ≤ M) (hj : 80 * j ≤ M) (hj0 : 0 ≤ j) (h1 : M ≤ 135 * x)
    (h : M * (x - 2) ≤ 5 * (2 * x + j) ^ 2) : M ≤ 30 * x := by
  by_contra hc
  push Not at hc
  have h2 : (2 * x + j) ^ 2 ≤ (2 * x + M / 80) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hc.le)
  have h4 := mul_le_mul_of_nonneg_right hM (show (0 : ℚ) ≤ M by linarith)
  have h5 := mul_le_mul_of_nonneg_right hc.le (show (0 : ℚ) ≤ M by linarith)
  nlinarith

/-- There are many points in huge parts. -/
lemma units_q {M a q j D : ℚ} (hM : 60000 ≤ M) (hj0 : 0 ≤ j) (ha : 0 ≤ a) (hj : 80 * j ≤ M) (hD : 150 * D ≤ M)
    (h1 : M ≤ 30 * a) (h2 : 100 * a < 45 * M) (h3 : 49 * a * M ≤ 98 * q + (j + 100 * D) * M)
    (h4 : q ≤ (a + j) * (a + j)) : False := by
  have hj' : j ≤ M / 80 := by linarith
  have h5 : q ≤ (a + M / 80) * (a + M / 80) := h4.trans (by gcongr)
  have h6 : (j + 100 * D) * M ≤ (M / 80 + 2 / 3 * M) * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 : 49 * a * M ≤ 98 * ((a + M / 80) * (a + M / 80)) + (M / 80 + 2 / 3 * M) * M := by linarith
  clear h3 h4 h5 h6 hD hj hj'
  have h8 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)
  have h9 : 0 < M * M := by positivity
  nlinarith

/-- The account in units. -/
lemma units_a {M k h q t l ν a s d j : ℚ} (hM : 60000 ≤ M) (hd : 150 * (d + 70) ≤ M) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hν : 0 ≤ ν) (hk : 0 ≤ k) (hj : 80 * j ≤ M)
    (acc : 1 + (k - 2 * h - q - t / 100 + 2 / 5 * l + ν - d) ≤ 0)
    (hh : h * M ≤ 30 * k) (h2 : 2 * q + t ≤ a + j) (h3 : a ≤ 2 * M + s) (h4 : a + s ≤ 2 * k) :
    49 * a + 100 * ν + 50 * s + 40 * l ≤ 98 * q + j + 100 * (d + 70) := by
  have k1 : h ≤ k * (30 / 60000) := by
    have h1 : h ≤ 30 * k / M := by rw [le_div_iff₀ (by linarith)]; exact hh
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have k2 : k ≤ 11 / 10 * M := by linarith
  have k3 : h ≤ 33 := by
    refine le_of_mul_le_mul_right (hh.trans ?_) (by linarith : (0 : ℚ) < M)
    linarith
  linarith

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X J : Finset P} {bag : P → V} {m n d : ℕ}

variable (B : BagJ tr X J bag m n d) (N : Normal fun t => (tr t).image bag)
include B

lemma BagJ.mpos : (0 : ℚ) < m := by
  have := B.H.hm
  exact_mod_cast (by omega : 0 < m)

omit B in
lemma sum_j : ∑ x, ((J \ X).filter fun p => bag p = x).card ≤ J.card :=
  (card_eq_sum_card_fiberwise (f := bag) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)).symm.le.trans
    (card_le_card sdiff_subset)

/-- **The numbers of the huge parts.** -/
theorem numbers (hd : 150 * (d + 70) ≤ m) {L : ℕ} (hjL : J.card ≤ L) (hL : 80 * L ≤ m)
    (hs : (hA N (X ∪ J) m).card ≤ 2 * m + ((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card)
    (hFJ : (hJ N J m).card ≤ 4 * (L * J.card) +
      2 * (((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card * J.card)) :
    45 * m ≤ 100 * (hA N (X ∪ J) m).card ∧
    49 * (m * (hA N (X ∪ J) m).card) + 100 * (hN N m).card +
      47 * (m * ((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card) ≤
        58 * (hO N J m).card + 40 * (hG N J (wt' (X ∪ J) bag) m).card + 6 * (L * m) + 100 * ((d + 70) * m) ∧
    2 * (hO N J m).card ≤ m * (hA N (X ∪ J) m).card := by
  have hM := B.mpos
  set w : V → ℕ := wt' (X ∪ J) bag with hw
  set j : V → ℕ := fun x => ((J \ X).filter fun p => bag p = x).card with hjd
  have sj : ∑ x, j x ≤ J.card := sum_j
  have acc : 1 + ∑ Y : N.P, keep N w m 0 Y ≤ 0 := account B.H N
  have hZH : ∀ {Y}, Z0 N w Y → ¬ Hg N m Y := fun {Y} h h' => by
    have := h.1; have := h'.1; omega
  set HH := univ.filter (Hg N m) with hHH
  set ka := ∑ Y ∈ HH, sz N Y with hka
  set qa := ∑ Y ∈ HH, cQ N Y with hqa
  set ta := ∑ Y ∈ HH, tt N Y with hta
  set la := ∑ Y ∈ univ.filter (fun Y => ¬ Z0 N w Y), cL N Y with hla
  set na := ∑ Y ∈ univ.filter (fun Y => ¬ Hg N m Y), cQ N Y with hna
  have e1 : qa = (hF N m).card := sum_hosts B N _
  have e2 : na = (hN N m).card := by
    rw [hna, hN]; convert sum_hosts B N (fun Y => ¬ Hg N m Y)
  -- the account
  have hdeg1 : ∀ Y, (0 : ℚ) ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / m := fun Y => by positivity
  have hdef : ∑ Y ∈ univ.filter (Z0 N w), (m - ∑ t, ct N Y t) ≤ d * m := by
    refine le_trans ?_ B.los
    have hp : ∀ Y : N.P, ∃ p, Z0 N w Y → p ∉ X ∪ J ∧ pa N p = Y := fun Y => by
      obtain ⟨x, rfl⟩ := N.surj Y
      obtain ⟨p, hp⟩ := card_pos.1 (by have := (B.H.w12 x).1; omega : 0 < (bp (X ∪ J) bag x).card)
      obtain ⟨p1, p2⟩ := mem_bp.1 hp
      exact ⟨p, fun _ => ⟨p1, by rw [pa, p2]⟩⟩
    choose p hp using hp
    have hin : Set.InjOn p (univ.filter (Z0 N w) : Finset N.P) := fun Y hY Y' hY' h => by
      rw [← (hp Y (mem_filter.1 (mem_coe.1 hY)).2).2, h, (hp Y' (mem_filter.1 (mem_coe.1 hY')).2).2]
    calc _ ≤ ∑ Y ∈ univ.filter (Z0 N w), (m - (univ.filter fun t => p Y ∈ tr t).card) := by
          refine sum_le_sum fun Y hY => Nat.sub_le_sub_left ?_ _
          have h2 := (hp Y (mem_filter.1 hY).2).2
          rw [card_filter]
          refine sum_le_sum fun t _ => ?_
          split_ifs with h
          · have := ct_mem B N h; rwa [h2] at this
          · exact Nat.zero_le _
      _ = ∑ q ∈ (univ.filter (Z0 N w)).image p, (m - (univ.filter fun t => q ∈ tr t).card) :=
          (sum_image (f := fun q => m - (univ.filter fun t => q ∈ tr t).card) hin).symm
      _ ≤ _ := sum_le_sum_of_subset fun q hq => by
          obtain ⟨Y, hY, rfl⟩ := mem_image.1 hq
          exact mem_compl.2 (hp Y (mem_filter.1 hY).2).1
  have h1 : (ka : ℚ) - 2 * HH.card - qa / m - ta / m / 100 + 2 / 5 * (la / m) +
      na / m - d ≤ ∑ Y, keep N w m 0 Y := by
    have h3 : (∑ Y ∈ univ.filter (Z0 N w), (1 - ((∑ t, ct N Y t : ℕ) : ℚ) / m)) ≤ d := by
      have h4 : ∀ Y, (1 - ((∑ t, ct N Y t : ℕ) : ℚ) / m) ≤ ((m - ∑ t, ct N Y t : ℕ) : ℚ) / m := fun Y => by
        rw [le_div_iff₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne', one_mul]
        have : (m : ℚ) ≤ (m - ∑ t, ct N Y t : ℕ) + (∑ t, ct N Y t : ℕ) := by
          exact_mod_cast (by omega : m ≤ (m - ∑ t, ct N Y t) + ∑ t, ct N Y t)
        linarith
      refine (sum_le_sum fun Y _ => h4 Y).trans ?_
      rw [← sum_div, div_le_iff₀ hM]
      exact_mod_cast hdef
    have h2 : ∀ Y, (if Hg N m Y then (sz N Y : ℚ) - 2 - (cQ N Y : ℚ) / m -
        (tt N Y : ℚ) / m / 100 else 0) + (if ¬ Z0 N w Y then 2 / 5 * ((cL N Y : ℚ) / m) else 0) +
        (if ¬ Hg N m Y then (cQ N Y : ℚ) / m else 0) - (if Z0 N w Y then
          (1 - ((∑ t, ct N Y t : ℕ) : ℚ) / m) else 0) ≤ keep N w m 0 Y := by
      intro Y
      have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
      rw [keep]
      by_cases h : Hg N m Y
      · have h' : ¬ Z0 N w Y := fun h' => hZH h' h
        rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_not.2 h), ite_eq_left h', ite_eq_right h']
        linarith
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_left h]
        by_cases h' : Z0 N w Y
        · have hq : cQ N Y = 0 :=
            sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; have := h'.1; omega)
          rw [ite_eq_right (not_not.2 h'), ite_eq_left h', ite_eq_left h', hq]
          rw [Nat.cast_zero]; linarith
        · rw [ite_eq_left h', ite_eq_right h', ite_eq_right h']; linarith
    refine le_trans ?_ (sum_le_sum fun Y _ => h2 Y)
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
      ← sum_filter,
      sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, 
      ← mul_sum, ← sum_div, ← sum_div, ← sum_div, ← sum_div, ← sum_div]
    simp only [hka, hqa, hta, hla, hna]
    push_cast at h3 ⊢; linarith
  -- there is a huge part, and huge parts are huge
  have hjQ : (80 * J.card : ℚ) ≤ m := by exact_mod_cast (by omega : 80 * J.card ≤ m)
  have hmQ : (60000 : ℚ) ≤ m := by exact_mod_cast B.H.hm
  have hhuge : ∀ Y ∈ HH, m ≤ 30 * sz N Y := by
    intro Y hY
    obtain ⟨h2, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_wP B.H N Y
    have h5 := Nat.mul_le_mul (wP_le B.H N Y) (wP_le B.H N Y)
    have g1 : m ≤ 135 * sz N Y := by
      have h6 : m * sz N Y ≤ 135 * sz N Y * sz N Y := by
        have : m * sz N Y ≤ 3 * (m * (sz N Y - 2)) := by
          rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have e1 : 3 * sz N Y * (3 * sz N Y) = 9 * (sz N Y * sz N Y) := by ring
        have e2 : 135 * sz N Y * sz N Y = 135 * (sz N Y * sz N Y) := by ring
        omega
      exact Nat.le_of_mul_le_mul_right h6 (by omega)
    have g2 : wP N (wj w j) Y ≤ 2 * sz N Y + J.card := by
      have h7 : wP N (wj w j) Y = ∑ x ∈ univ.filter (fun x => N.π x = Y), w x + ∑ x ∈ univ.filter (fun x => N.π x = Y), j x := by
        rw [wP, ← sum_add_distrib]; rfl
      have h8 : ∑ x ∈ univ.filter (fun x => N.π x = Y), w x ≤ 2 * sz N Y := by
        rw [sz, mul_comm, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x _ => (B.H.w12 x).2
      have h9 := (sum_le_sum_of_subset (f := j) (subset_univ (univ.filter fun x => N.π x = Y))).trans sj
      omega
    have g3 := Nat.mul_le_mul g2 g2
    have g4 : m * (sz N Y - 2) ≤ 5 * ((2 * sz N Y + J.card) * (2 * sz N Y + J.card)) :=
      h3.le.trans (Nat.mul_le_mul_left 5 ((Nat.le_of_mul_le_mul_left h4 two_pos).trans g3))
    have g5 : (m * (sz N Y - 2) : ℚ) ≤ 5 * (2 * sz N Y + J.card) ^ 2 := by
      have h8 : ((sz N Y - 2 : ℕ) : ℚ) = sz N Y - 2 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← h8, sq]; exact_mod_cast g4
    have := units_h hmQ hjQ (by positivity) (by exact_mod_cast g1) g5
    exact_mod_cast this
  have hHne : HH.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h2 : ∀ Y, (cQ N Y : ℚ) / m - 1 / 5 * ((cL N Y : ℚ) / m) ≤ keep N w m 0 Y := by
      intro Y
      have hY : ¬ Hg N m Y := fun h' => by
        have : Y ∈ HH := mem_filter.2 ⟨mem_univ _, h'⟩
        rw [h] at this; simp at this
      have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
      rw [keep, ite_eq_right hY]
      by_cases h' : Z0 N w Y
      swap
      · rw [ite_eq_right h']; linarith
      rw [ite_eq_left h']
      have hq : cQ N Y = 0 :=
        sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; have := h'.1; omega)
      have he : cE N Y = 0 :=
        sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; have := h'.1; omega)
      have ht : tt N Y = 0 := by
        rw [tt_eq', filter_eq_empty_iff.2 fun B hB => h'.2.2 B hB, sum_empty]
      have h3 := split_deg B.H.card3 N Y
      have h4 : ∑ t, ct N Y t = cL N Y := by
        simp only [tt] at ht
        omega
      have h5 : m ≤ (∑ t, ct N Y t) + n := by
        obtain ⟨x, rfl⟩ := N.surj Y
        have k1 := B.H.deg_ge x
        change m * w x ≤ _ + n * w x at k1
        rw [h'.2.1 x rfl, mul_one, mul_one] at k1
        refine k1.trans (Nat.add_le_add_right ?_ _)
        rw [← sum_deg N (N.π x)]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ (tr t).image bag).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      rw [h4] at h5
      rw [h4, hq]
      have h6 : (1 - n / m : ℚ) ≤ (cL N Y : ℚ) / m := by
        rw [le_div_iff₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne']
        have : (m : ℚ) ≤ cL N Y + n := by exact_mod_cast h5
        linarith
      have h7 : (n : ℚ) / m ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hM (by norm_num)]
        have : (8 * n : ℚ) ≤ m := by exact_mod_cast B.H.hn
        linarith
      push_cast
      linarith
    have h3 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset N.P)) => h2 Y
    rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div] at h3
    have h4 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le B.H.card3 N
    have h5 := div_le_div_of_nonneg_right h4 hM.le
    have h6 : (0 : ℚ) ≤ (∑ Y : N.P, (cL N Y : ℚ)) / m := by positivity
    linarith
  have hK2 : m ≤ 30 * ka := by
    obtain ⟨Y, hY⟩ := hHne
    refine (hhuge Y hY).trans (Nat.mul_le_mul_left _ ?_)
    exact single_le_sum (f := fun Y => sz N Y) (fun _ _ => Nat.zero_le _) hY
  have hH1 : HH.card * m ≤ 30 * ka := by
    rw [hka, mul_sum, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hhuge
  -- degrees
  have hac := hA_card B N
  set A := hA N (X ∪ J) m with hAdef
  have hdeg : 2 * qa + ta ≤ m * A.card + m * J.card := by
    have h0 : ∑ Y ∈ HH, ∑ x ∈ univ.filter (fun x => N.π x = Y), j x ≤ J.card := by
      refine le_trans ?_ sj
      rw [← sum_fiberwise (s := univ) (g := N.π)]
      exact sum_le_sum_of_subset (subset_univ _)
    refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left m h0) _)
    rw [hac, hqa, hta, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    have h2 := split_deg B.H.card3 N Y
    have h3 : ∑ t, ct N Y t ≤ m * ∑ x ∈ univ.filter (fun x => N.π x = Y), (bp (X ∪ J) bag x).card +
        m * ∑ x ∈ univ.filter (fun x => N.π x = Y), j x := by
      rw [← sum_deg N Y, ← mul_add, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun x _ => B.H.deg_le x
    simp only [tt]; omega
  have hO2 : 2 * (hO N J m).card ≤ m * A.card := by
    have K := host_hF B N
    have h1 : (hO N J m).card * 2 ≤ ∑ p ∈ A, ((hO N J m).filter fun t => p ∈ tr t).card := by
      simp only [card_filter _ (hO N J m)]
      rw [sum_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      rw [← card_filter, ← K.two t ht]
      exact card_le_card fun p hp => mem_filter.2 ⟨K.subA t ht hp, K.sub t ht hp⟩
    have h2 := sum_le_card_nsmul A (fun p => ((hO N J m).filter fun t => p ∈ tr t).card) m fun p _ =>
      (card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩).trans (B.Γ.deg p)
    rw [smul_eq_mul, mul_comm A.card] at h2
    omega
  -- the bags
  set 𝓢 := univ.filter (fun x : V => Hg N m (N.π x)) with h𝓢
  have hfib : ∀ f : V → ℕ, ∑ Y ∈ HH, ∑ x ∈ univ.filter (fun x => N.π x = Y), f x = ∑ x ∈ 𝓢, f x := by
    intro f
    rw [← sum_fiberwise_of_maps_to (s := 𝓢) (t := HH) (g := N.π)
      fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩]
    refine sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl
    ext x; simp only [h𝓢, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (mem_filter.1 hY).2, h⟩, fun h => h.2⟩
  have eA : A.card = ∑ x ∈ 𝓢, w x := by rw [hac, hfib]
  have eK : ka = ∑ x ∈ 𝓢, 1 := by
    rw [← hfib, hka]; exact sum_congr rfl fun Y _ => by rw [sz, card_eq_sum_ones]
  have hw1 : ∀ x, 1 ≤ w x ∧ w x ≤ 2 := B.H.w12
  have b2 : ka ≤ A.card := by
    rw [eA, eK]; exact sum_le_sum fun x _ => (hw1 x).1
  set sa := (𝓢.filter fun x => w x = 1).card with hsa
  have b3 : A.card + sa ≤ 2 * ka := by
    rw [eA, eK, hsa, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := hw1 x
    change w x + _ ≤ 2 * 1
    split_ifs <;> omega
  have b5 : (A.filter fun p => w (bag p) = 1).card ≤ sa := by
    refine card_le_card_of_injOn bag (fun p hp => ?_) fun p hp q hq hpq => ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hp)
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 h2).2.2⟩, h3⟩)
    · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h2', -⟩ := mem_filter.1 (mem_coe.1 hq)
      exact card_le_one.1 (le_of_eq h3) p (mem_bp.2 ⟨(mem_filter.1 h2).2.1, rfl⟩) q
        (mem_bp.2 ⟨(mem_filter.1 h2').2.1, hpq.symm⟩)
  have h7 : (hO N J m).card ≤ (hG N J w m).card + la := not_good B N
  have h7' : (hF N m).card = (hO N J m).card + (hJ N J m).card := hF_eq B N
  -- the lines in huge parts
  have hqA : qa ≤ (A.card + J.card) * (A.card + J.card) := by
    have h0 : ∑ Y ∈ HH, wP N (wj w j) Y ≤ A.card + J.card := by
      have h0 : ∑ Y ∈ HH, ∑ x ∈ univ.filter (fun x => N.π x = Y), j x ≤ J.card := by
        refine le_trans ?_ sj
        rw [← sum_fiberwise (s := univ) (g := N.π)]
        exact sum_le_sum_of_subset (subset_univ _)
      rw [hac]
      refine le_trans (le_of_eq ?_) (Nat.add_le_add_left h0 _)
      rw [← sum_add_distrib]
      refine sum_congr rfl fun Y _ => ?_
      rw [← sum_add_distrib]; rfl
    refine le_trans ?_ (Nat.mul_le_mul h0 h0)
    rw [hqa, sum_mul]
    refine sum_le_sum fun Y hY => ?_
    have h3 := q_wP B.H N Y
    refine (Nat.le_of_mul_le_mul_left h3 two_pos).trans (Nat.mul_le_mul_left _ ?_)
    exact single_le_sum (f := fun Y => wP N (wj w j) Y) (fun _ _ => Nat.zero_le _) hY
  have c2 : (HH.card * m : ℚ) ≤ 30 * ka := by exact_mod_cast hH1
  have c3 : (2 * qa + ta : ℚ) ≤ m * A.card + m * J.card := by exact_mod_cast hdeg
  have c4 : (A.card : ℚ) ≤ 2 * m + sa := by exact_mod_cast hs.trans (Nat.add_le_add_left b5 _)
  have c5 : (A.card + sa : ℚ) ≤ 2 * ka := by exact_mod_cast b3
  have c7 : (150 * (d + 70) : ℚ) ≤ m := by exact_mod_cast hd
  have c8 : (qa : ℚ) ≤ (A.card + J.card) * (A.card + J.card) := by exact_mod_cast hqA
  have c9 : (m : ℚ) ≤ 30 * A.card := by exact_mod_cast hK2.trans (Nat.mul_le_mul_left _ b2)
  have r := units_a (M := m) (k := ka) (h := HH.card) (q := qa / m) (t := ta / m) (l := la / m) (ν := na / m)
    (a := A.card) (s := sa) (d := d) (j := J.card) hmQ c7 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hjQ (by linarith) c2
    (by rw [← mul_div_assoc, ← add_div, div_le_iff₀ hM]; linarith) c4 c5
  refine ⟨?_, ?_, hO2⟩
  · have r1 : (49 * A.card : ℚ) ≤ 98 * (qa / m) + J.card + 100 * (d + 70) := by
      have : (0 : ℚ) ≤ la / m := by positivity
      have : (0 : ℚ) ≤ na / m := by positivity
      have : (0 : ℚ) ≤ sa := by positivity
      linarith
    have r2 : (49 * A.card * m : ℚ) ≤ 98 * qa + (J.card + 100 * (d + 70)) * m := by
      have h8 := mul_le_mul_of_nonneg_right r1 hM.le
      have h10 : ((98 * (qa / m) + J.card + 100 * (d + 70)) * m : ℚ) = 98 * qa + (J.card + 100 * (d + 70)) * m := by
        rw [add_assoc, add_mul, mul_assoc, div_mul_cancel₀ _ hM.ne']
      linarith
    by_contra hcon
    push Not at hcon
    have hcon : (100 * A.card : ℚ) < 45 * m := by exact_mod_cast hcon
    exact units_q hmQ (by positivity) (by positivity) hjQ c7 c9 hcon r2 c8
  · have h8 : (49 * (m * A.card) + 100 * na + 50 * (m * sa) + 40 * la : ℚ) ≤
        98 * qa + J.card * m + 100 * ((d + 70) * m) := by
      have h8 := mul_le_mul_of_nonneg_right r hM.le
      have h9 : ((49 * A.card + 100 * (na / m) + 50 * sa + 40 * (la / m)) * m : ℚ) =
          49 * (m * A.card) + 100 * na + 50 * (m * sa) + 40 * la := by field_simp
      have h10 : ((98 * (qa / m) + J.card + 100 * (d + 70)) * m : ℚ) = 98 * qa + J.card * m + 100 * ((d + 70) * m) := by
        rw [add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hM.ne', mul_assoc]
      linarith
    have h9 : 49 * (m * A.card) + 100 * na + 50 * (m * sa) + 40 * la ≤ 98 * qa + J.card * m + 100 * ((d + 70) * m) := by
      exact_mod_cast h8
    set sA := (A.filter fun p => w (bag p) = 1).card with hsA
    have h11 := Nat.mul_le_mul_left m b5
    have j1 := Nat.mul_le_mul_right m hjL
    have j2 := Nat.mul_le_mul_left L hjL
    have j3 : 80 * (L * L) ≤ L * m := by
      have := Nat.mul_le_mul_left L hL; rw [mul_left_comm] at this; exact this
    have j4 : 80 * (sA * J.card) ≤ m * sA := by
      have := Nat.mul_le_mul_left sA (show 80 * J.card ≤ m by omega)
      rw [mul_left_comm, mul_comm sA m] at this; exact this
    change (hJ N J m).card ≤ 4 * (L * J.card) + 2 * (sA * J.card) at hFJ
    rw [e1] at h9
    rw [e2] at h9
    omega

/-- the points in parts of the kind `Z0` -/
noncomputable def zS (Z : Finset P) (bag : P → V) : Finset P :=
  univ.filter fun p => p ∉ Z ∧ Z0 N (wt' Z bag) (pa N p)

/-- the outer point of a line -/
noncomputable def zz (Z : Finset P) (bag : P → V) (N : Normal fun t => (tr t).image bag) (d : P)
    (t : T) : P := if h : ∃ p, outer N (wt' Z bag) t p then h.choose else d

/-- the number of lines hosted by other parts at a point -/
noncomputable def nz' (m : ℕ) (z : P) : ℕ := ((hN N m).filter fun t => z ∈ tr t).card
/-- the number of lines through `J` hosted by huge parts at a point -/
noncomputable def nj (J : Finset P) (m : ℕ) (z : P) : ℕ := ((hJ N J m).filter fun t => z ∈ tr t).card

local notation "ZZ" => X ∪ J
local notation "Gd" => hG N J (wt' (X ∪ J) bag) m

omit B in
lemma zz_outer (d : P) {t : T} (ht : t ∈ Gd) : outer N (wt' ZZ bag) t (zz ZZ bag N d t) := by
  have h := (mem_filter.1 ht).2
  unfold zz; rw [dite_eq_left h]; exact h.choose_spec

lemma sum_one (F : Finset T) (hF : ∀ t ∈ F, ∃ Y, ct N Y t = 2) :
    ∑ z ∈ zS N ZZ bag, (F.filter fun t => z ∈ tr t).card ≤ F.card := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨Y, h2⟩ := hF t ht
  rw [← card_filter, card_le_one]
  intro p hp q hq
  obtain ⟨p1, p2⟩ := mem_filter.1 hp
  obtain ⟨q1, q2⟩ := mem_filter.1 hq
  exact outer_unique B N h2 ⟨p2, (mem_filter.1 p1).2.2⟩ ⟨q2, (mem_filter.1 q1).2.2⟩

lemma sum_nz' : ∑ z ∈ zS N ZZ bag, nz' N m z ≤ (hN N m).card :=
  sum_one B N _ fun t ht => by
    obtain ⟨-, Y, -, h2⟩ := mem_filter.1 ht; exact ⟨Y, h2⟩

lemma sum_nj : ∑ z ∈ zS N ZZ bag, nj N J m z ≤ (hJ N J m).card :=
  sum_one B N _ fun t ht => by
    obtain ⟨-, Y, -, h2⟩ := mem_filter.1 (mem_filter.1 ht).1; exact ⟨Y, h2⟩

/-- Almost all lines at a point of a part `Z0` are good, or hosted by other parts, or meet `J`. -/
lemma gz_big (d' : P) {z : P} (hz : z ∈ zS N ZZ bag) :
    m ≤ gz Gd (zz ZZ bag N d') z + nz' N m z + nj N J m z +
      (m - (univ.filter fun t => z ∈ tr t).card) := by
  obtain ⟨-, hzX, hZ⟩ := mem_filter.1 hz
  have h4 : (univ.filter fun t' => z ∈ tr t') ⊆
      ((Gd).filter fun t' => zz ZZ bag N d' t' = z) ∪
        ((hN N m).filter (fun t' => z ∈ tr t') ∪ (hJ N J m).filter fun t' => z ∈ tr t') := by
    intro t' ht'
    have ht' := (mem_filter.1 ht').2
    have ho : outer N (wt' ZZ bag) t' z := ⟨ht', hZ⟩
    obtain ⟨Y, hY⟩ := hosted B N ho
    by_cases h : Hg N m Y
    · have h5 : t' ∈ hF N m := mem_filter.2 ⟨mem_univ _, Y, h, hY⟩
      by_cases h6 : ∀ p ∈ tr t', p ∉ J
      · have h7 : t' ∈ Gd := mem_filter.2 ⟨mem_filter.2 ⟨h5, h6⟩, _, ho⟩
        exact mem_union_left _ (mem_filter.2 ⟨h7, outer_unique B N hY (zz_outer N d' h7) ho⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨h5, h6⟩, ht'⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, ht'⟩))
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  simp only [gz, nz', nj]; omega

lemma zz_spec (d' : P) : ∀ t ∈ Gd, zz ZZ bag N d' t ∈ tr t ∧ zz ZZ bag N d' t ∉ hA N ZZ m := fun t ht =>
  ⟨(zz_outer N d' ht).1, fun h => by
    have h1 := (zz_outer N d' ht).2.1
    have h2 := (mem_filter.1 h).2.2.1
    omega⟩

lemma zz_mem (d' : P) : ∀ t ∈ Gd, zz ZZ bag N d' t ∈ zS N ZZ bag := fun t ht =>
  mem_filter.2 ⟨mem_univ _, fun h => (mem_union.1 h).elim (B.avoid t _ (zz_outer N d' ht).1)
    ((mem_filter.1 (mem_filter.1 ht).1).2 _ (zz_outer N d' ht).1), (zz_outer N d' ht).2⟩

end ReflChain
