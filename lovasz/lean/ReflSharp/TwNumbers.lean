import ReflSharp.TwBags

/-! The numbers of the huge parts. The lines that all points lose together are counted once. -/

namespace ReflSharp.Tw

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp)
open OddOrders (tt sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

/-- The account in units. -/
lemma units_a {M k h q t l ν a s d : ℚ} (hM : 1000000 ≤ M) (hd : 70 * (d + 140) ≤ M) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hν : 0 ≤ ν) (hk : 0 ≤ k) (acc : 1 + (k - 2 * h - q - t / 100 + 2 / 5 * l + ν - d) ≤ 0)
    (hh : h * M ≤ 60 * k) (h2 : 2 * q + t ≤ a) (h3 : a ≤ 2 * M + s) (h4 : a + s ≤ 2 * k) :
    49 * a + 100 * ν + 50 * s + 40 * l ≤ 98 * q + 100 * (d + 140) := by
  have k1 : h ≤ k * (60 / 1000000) := by
    have h1 : h ≤ 60 * k / M := by rw [le_div_iff₀ (by linarith)]; exact hh
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have k2 : k ≤ 11 / 10 * M := by linarith
  have k3 : h ≤ 66 := by
    refine le_of_mul_le_mul_right (hh.trans ?_) (by linarith : (0 : ℚ) < M)
    linarith
  linarith

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n d e : ℕ}

/-- the size of the bag of a point -/
noncomputable abbrev wt' (X : Finset P) (bag : P → V) (x : V) : ℕ := (bp X bag x).card

variable (B : BagL tr X bag m n d e) (N : Normal fun t => (tr t).image bag)
include B

lemma BagL.mpos : (0 : ℚ) < m := by
  have := B.H.hm
  exact_mod_cast (by omega : 0 < m)

/-- **The numbers of the huge parts.** -/
theorem numbers (hs : (hA N X m).card ≤ 2 * m + ((hA N X m).filter fun p => wt' X bag (bag p) = 1).card) :
    46 * m ≤ 100 * (hA N X m).card ∧
    49 * (m * (hA N X m).card) + 100 * (hN N m).card +
      50 * (m * ((hA N X m).filter fun p => wt' X bag (bag p) = 1).card) ≤
        58 * (hF N m).card + 40 * (hG N (wt' X bag) m).card + 100 * ((d + 140) * m) ∧
    2 * (hF N m).card ≤ m * (hA N X m).card := by
  have hM := B.mpos
  set w : V → ℕ := wt' X bag with hw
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
    have hp : ∀ Y : N.P, ∃ p, Z0 N w Y → p ∉ X ∧ pa N p = Y := fun Y => by
      obtain ⟨x, rfl⟩ := N.surj Y
      obtain ⟨p, hp⟩ := card_pos.1 (by have := (B.H.w12 x).1; omega : 0 < (bp X bag x).card)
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
  have hhuge : ∀ Y ∈ HH, m ≤ 60 * sz N Y := by
    intro Y hY
    obtain ⟨h2, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_wP B.H N Y
    have h5 := Nat.mul_le_mul (wP_le B.H N Y) (wP_le B.H N Y)
    have h6 : m * sz N Y ≤ 60 * sz N Y * sz N Y := by
      have : m * sz N Y ≤ 3 * (m * (sz N Y - 2)) := by
        rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
      have e1 : 2 * sz N Y * (2 * sz N Y) = 4 * (sz N Y * sz N Y) := by ring
      have e2 : 60 * sz N Y * sz N Y = 60 * (sz N Y * sz N Y) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h6 (by omega)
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
      have h7 := B.H.θn
      push_cast
      linarith
    have h3 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset N.P)) => h2 Y
    rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div] at h3
    have h4 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le B.H.card3 N
    have h5 := div_le_div_of_nonneg_right h4 hM.le
    have h6 : (0 : ℚ) ≤ (∑ Y : N.P, (cL N Y : ℚ)) / m := by positivity
    linarith
  have hK1 : m ≤ 60 * ka := by
    obtain ⟨Y, hY⟩ := hHne
    refine (hhuge Y hY).trans (Nat.mul_le_mul_left _ ?_)
    exact single_le_sum (f := fun Y => sz N Y) (fun _ _ => Nat.zero_le _) hY
  have hK2 : m ≤ 21 * ka := by
    obtain ⟨Y, hY⟩ := hHne
    refine le_trans ?_ (Nat.mul_le_mul_left 21 (single_le_sum (f := fun Y => sz N Y)
      (fun _ _ => Nat.zero_le _) hY))
    have g1 := hhuge Y hY
    have g0 := B.H.hm
    obtain ⟨-, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_wP B.H N Y
    have h5 := Nat.mul_le_mul (wP_le B.H N Y) (wP_le B.H N Y)
    have h6 : m * sz N Y ≤ 21 * sz N Y * sz N Y := by
      have : 20 * (m * sz N Y) ≤ 21 * (m * (sz N Y - 2)) := by
        rw [mul_left_comm, mul_left_comm 21]; exact Nat.mul_le_mul_left _ (by omega)
      have e1 : 2 * sz N Y * (2 * sz N Y) = 4 * (sz N Y * sz N Y) := by ring
      have e2 : 21 * sz N Y * sz N Y = 21 * (sz N Y * sz N Y) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h6 (by omega)
  have hH1 : HH.card * m ≤ 60 * ka := by
    rw [hka, mul_sum, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hhuge
  -- degrees
  have hac := hA_card B N
  set A := hA N X m with hAdef
  have hdeg : 2 * qa + ta ≤ m * A.card := by
    rw [hac, hqa, hta, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    have h2 := split_deg B.H.card3 N Y
    have h3 : ∑ t, ct N Y t ≤ m * ∑ x ∈ univ.filter (fun x => N.π x = Y), (bp X bag x).card := by
      rw [← sum_deg N Y, mul_sum]
      exact sum_le_sum fun x _ => B.H.deg_le x
    simp only [tt]; omega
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
  have h7 : (hF N m).card ≤ (hG N w m).card + la := not_good B N
  -- the lines in huge parts
  have hqA : qa ≤ A.card * A.card := by
    have h2 : ∀ Y, wP N w Y = ∑ x ∈ univ.filter (fun x => N.π x = Y), (bp X bag x).card := fun Y => rfl
    rw [hqa, hac, sum_mul]
    refine sum_le_sum fun Y hY => ?_
    have h3 : 2 * cQ N Y ≤ 2 * (wP N w Y * wP N w Y) := q_wP B.H N Y
    refine le_trans (by omega : cQ N Y ≤ wP N w Y * wP N w Y) (Nat.mul_le_mul_left _ ?_)
    exact single_le_sum (f := fun Y => wP N w Y) (fun _ _ => Nat.zero_le _) hY
  have c2 : (HH.card * m : ℚ) ≤ 60 * ka := by exact_mod_cast hH1
  have c3 : (2 * qa + ta : ℚ) ≤ m * A.card := by exact_mod_cast hdeg
  have c4 : (A.card : ℚ) ≤ 2 * m + sa := by exact_mod_cast hs.trans (Nat.add_le_add_left b5 _)
  have c5 : (A.card + sa : ℚ) ≤ 2 * ka := by exact_mod_cast b3
  have c6 : (1000000 : ℚ) ≤ m := by exact_mod_cast B.H.hm
  have c7 : (70 * (d + 140) : ℚ) ≤ m := by exact_mod_cast B.hd
  have c8 : (qa : ℚ) ≤ A.card * A.card := by exact_mod_cast hqA
  have c9 : (m : ℚ) ≤ 21 * A.card := by exact_mod_cast hK2.trans (Nat.mul_le_mul_left _ b2)
  have r := units_a (M := m) (k := ka) (h := HH.card) (q := qa / m) (t := ta / m) (l := la / m) (ν := na / m)
    (a := A.card) (s := sa) (d := d) c6 c7 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith) c2
    (by rw [← mul_div_assoc, ← add_div, div_le_iff₀ hM]; linarith) c4 c5
  refine ⟨?_, ?_, ?_⟩
  · have r1 : (49 * A.card : ℚ) ≤ 98 * (qa / m) + 100 * (d + 140) := by
      have : (0 : ℚ) ≤ la / m := by positivity
      have : (0 : ℚ) ≤ na / m := by positivity
      have : (0 : ℚ) ≤ sa := by positivity
      linarith
    have r2 : (49 * A.card * m : ℚ) ≤ 98 * (A.card * A.card) + 100 * (d + 140) * m := by
      have h8 := mul_le_mul_of_nonneg_right r1 hM.le
      rw [add_mul, mul_assoc 98, div_mul_cancel₀ _ hM.ne'] at h8
      linarith
    by_contra hcon
    push Not at hcon
    have hcon : (100 * A.card : ℚ) < 46 * m := by exact_mod_cast hcon
    have r3 := mul_nonneg (sub_nonneg.2 c9) (sub_nonneg.2 hcon.le)
    have r4 := mul_le_mul_of_nonneg_right c7 hM.le
    nlinarith
  · have h8 : (49 * (m * A.card) + 100 * na + 50 * (m * sa) + 40 * la : ℚ) ≤
        98 * qa + 100 * ((d + 140) * m) := by
      have h8 := mul_le_mul_of_nonneg_right r hM.le
      have h9 : ((49 * A.card + 100 * (na / m) + 50 * sa + 40 * (la / m)) * m : ℚ) =
          49 * (m * A.card) + 100 * na + 50 * (m * sa) + 40 * la := by field_simp
      have h10 : ((98 * (qa / m) + 100 * (d + 140)) * m : ℚ) = 98 * qa + 100 * ((d + 140) * m) := by
        field_simp
      linarith
    have h9 : 49 * (m * A.card) + 100 * na + 50 * (m * sa) + 40 * la ≤ 98 * qa + 100 * ((d + 140) * m) := by
      exact_mod_cast h8
    have h11 := Nat.mul_le_mul_left m b5
    rw [← e1, ← e2] at *
    omega
  · rw [← e1]; omega

/-- the points in parts of the kind `Z0` -/
noncomputable def zS (X : Finset P) (bag : P → V) : Finset P :=
  univ.filter fun p => p ∉ X ∧ Z0 N (wt' X bag) (pa N p)

/-- the outer point of a line -/
noncomputable def zz (X : Finset P) (bag : P → V) (N : Normal fun t => (tr t).image bag) (d : P)
    (t : T) : P := if h : ∃ p, outer N (wt' X bag) t p then h.choose else d

/-- the number of lines hosted by other parts at a point -/
noncomputable def nz' (m : ℕ) (z : P) : ℕ := ((hN N m).filter fun t => z ∈ tr t).card

omit B in
lemma zz_outer (d : P) {t : T} (ht : t ∈ hG N (wt' X bag) m) :
    outer N (wt' X bag) t (zz X bag N d t) := by
  have h := (mem_filter.1 ht).2
  unfold zz; rw [dite_eq_left h]; exact h.choose_spec

lemma sum_nz' : ∑ z ∈ zS N X bag, nz' N m z ≤ (hN N m).card := by
  simp only [nz', card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨-, Y, -, h2⟩ := mem_filter.1 ht
  rw [← card_filter, card_le_one]
  intro p hp q hq
  obtain ⟨p1, p2⟩ := mem_filter.1 hp
  obtain ⟨q1, q2⟩ := mem_filter.1 hq
  exact outer_unique B N h2 ⟨p2, (mem_filter.1 p1).2.2⟩ ⟨q2, (mem_filter.1 q1).2.2⟩

/-- Almost all lines at a point of a part `Z0` are good, or hosted by other parts. -/
lemma gz_big (d' : P) {z : P} (hz : z ∈ zS N X bag) :
    m ≤ gz (hG N (wt' X bag) m) (zz X bag N d') z + nz' N m z +
      (m - (univ.filter fun t => z ∈ tr t).card) := by
  obtain ⟨-, hzX, hZ⟩ := mem_filter.1 hz
  have h4 : (univ.filter fun t' => z ∈ tr t') ⊆
      ((hG N (wt' X bag) m).filter fun t' => zz X bag N d' t' = z) ∪
        (hN N m).filter fun t' => z ∈ tr t' := by
    intro t' ht'
    have ht' := (mem_filter.1 ht').2
    have ho : outer N (wt' X bag) t' z := ⟨ht', hZ⟩
    obtain ⟨Y, hY⟩ := hosted B N ho
    by_cases h : Hg N m Y
    · have h5 : t' ∈ hG N (wt' X bag) m :=
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, _, ho⟩
      exact mem_union_left _ (mem_filter.2 ⟨h5, outer_unique B N hY (zz_outer N d' h5) ho⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, ht'⟩)
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  simp only [gz, nz']; omega

lemma zz_spec (d' : P) : ∀ t ∈ hG N (wt' X bag) m,
    zz X bag N d' t ∈ tr t ∧ zz X bag N d' t ∉ hA N X m := fun t ht =>
  ⟨(zz_outer N d' ht).1, fun h => by
    have h1 := (zz_outer N d' ht).2.1
    have h2 := (mem_filter.1 h).2.2.1
    omega⟩

lemma zz_mem (d' : P) : ∀ t ∈ hG N (wt' X bag) m, zz X bag N d' t ∈ zS N X bag := fun t ht =>
  mem_filter.2 ⟨mem_univ _, B.avoid t _ (zz_outer N d' ht).1, (zz_outer N d' ht).2⟩

end ReflSharp.Tw
