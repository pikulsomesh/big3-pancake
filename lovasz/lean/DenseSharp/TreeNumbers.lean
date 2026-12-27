import DenseSharp.TreeCombine

/-! The numbers of the huge parts. -/

namespace DenseSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Dense
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp)
open OddOrders (tt sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

/-- The account in units. -/
lemma units_a {k h q t l ν a e s d D y z : ℚ} (hd : 0 ≤ d) (hD : 0 ≤ D) (hz : 0 ≤ z)
    (hy1 : y ≤ 1 / 30) (hX : 2 * D + z + 2000 * d ≤ 1 / 300) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hν : 0 ≤ ν) (hs : 0 ≤ s) (he : e ≤ 3)
    (acc : k - 2 * h - q - t / 100 + 23 / 50 * l + ν - D ≤ 0) (hh : h ≤ 120 * k * d)
    (hk : 1 ≤ 120 * k) (h2 : 2 * q + t ≤ a) (h3 : a ≤ k + (e + y)) (h4 : a + s ≤ 2 * k + z) :
    1 ≤ 75 * a ∧ 49 * (a - 2 * q) + 46 * l + 100 * ν ≤ 50 * (2 * D + z + 2000 * d) ∧
      s ≤ 2 * D + z + 2000 * d ∧ a ≤ 2 * e + 2 * y + (2 * D + z + 2000 * d) := by
  have k0 : 0 ≤ k := by linarith
  have p1 : k * d ≤ k * (1 / 600000) := mul_le_mul_of_nonneg_left (by linarith) k0
  have k4 : k ≤ 4 := by linarith
  have p3 : k * d ≤ 4 * d := mul_le_mul_of_nonneg_right k4 hd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The inequality (6) in units. -/
lemma units_b {q g l ν a η X : ℚ} (hη1 : η ≤ 1 / 20000) (hX : X ≤ 1 / 50000)
    (hg : 0 ≤ g) (h1 : 1 ≤ 75 * a) (hν : 0 ≤ ν) (hl : 0 ≤ l) (h2' : 2 * q ≤ a)
    (h2 : 49 * (a - 2 * q) + 46 * l + 100 * ν ≤ 50 * X)
    (h5 : q ≤ g + l)
    (h6 : 2 * g * (1 - η) - 2 * ν + 2 * g + 2 * q - a ≤ g * (a + 3 * η)) :
    3999 ≤ 1000 * a := by
  have p1 : g * η ≤ g * (1 / 20000) := mul_le_mul_of_nonneg_left hη1 hg
  have h7 : g * (4 - a) ≤ (a - 2 * q) + 2 * ν + 5 * (g * η) := by nlinarith
  have h8 : g * (4 - a) ≤ 103 / 100 * X + g * (5 / 20000) := by linarith
  have a3 : 39 ≤ 10 * a := by
    by_contra hcon
    push Not at hcon
    have g1 : 1 / 160 ≤ g := by linarith
    have p2 : g * (1 / 10) ≤ g * (4 - a) := mul_le_mul_of_nonneg_left (by linarith) hg
    linarith
  by_contra hcon
  push Not at hcon
  have p2 : g * (1 / 1000) ≤ g * (4 - a) := mul_le_mul_of_nonneg_left (by linarith) hg
  linarith

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {lo : P → ℕ} {m n e r S : ℕ}

variable (B : BagS tr X bag lo m n e r S) (N : Normal fun t => (tr t).image bag)
include B

lemma BagS.mpos : (0 : ℚ) < m := by
  have := B.H.hm
  exact_mod_cast (by omega : 0 < m)

/-- The lines at a part of the kind `Z0`. -/
lemma deg_Z0 {Y : N.P} (hY : Z0 N (wt' X bag) Y) : m ≤ cL N Y +
      ∑ x ∈ univ.filter (fun x => N.π x = Y), ∑ p ∈ bp X bag x, lo p ∧ m ≤ cL N Y + n := by
  obtain ⟨h1, h2, h3⟩ := hY
  obtain ⟨y, rfl⟩ := N.surj Y
  have hf : univ.filter (fun x => N.π x = N.π y) = {y} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' => one_inj N h1 h', fun h' => h' ▸ rfl⟩
  have hq : cQ N (N.π y) = 0 :=
    sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N (N.π y) t; omega)
  have he : cE N (N.π y) = 0 :=
    sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N (N.π y) t; omega)
  have ht : ∑ B ∈ big N, cT N B (N.π y) = 0 :=
    sum_eq_zero fun B hB => cT_zero' N (h3 B hB)
  have h4 := split_deg B.H.card3 N (N.π y)
  have h5 := sum_deg N (N.π y)
  have h6 := B.H.deg_lo y
  have h8 := B.H.lo_le y
  have h7 : (bp X bag y).card = 1 := h2 y rfl
  rw [hf, sum_singleton] at h5 ⊢
  rw [h7, mul_one] at h6 h8
  omega

/-- The loss of the parts of the kind `Z0`. -/
lemma loss_Z0 : ∑ Y ∈ univ.filter (Z0 N (wt' X bag)), m ≤
    ∑ Y ∈ univ.filter (Z0 N (wt' X bag)), cL N Y + 2 * r * m := by
  refine (sum_le_sum fun _ hY => (deg_Z0 B N (mem_filter.1 hY).2).1).trans ?_
  rw [sum_add_distrib]
  refine Nat.add_le_add_left (le_trans ?_ B.loss) _
  refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
  rw [sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := N.π) fun _ _ => mem_univ _]
  refine le_of_eq ?_
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun p => p ∉ X)) (t := univ) (g := bag)
    fun _ _ => mem_univ _]
  refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
  ext p; simp [mem_bp]

/-- There is a huge part. -/
lemma huge_ne : (univ.filter (Hg N m)).Nonempty := by
  have hM := B.mpos
  have acc : 1 + ∑ Y : N.P, keep N (wt' X bag) m Y ≤ 0 := account B.H N
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h1 : ∀ Y, (cQ N Y : ℚ) / m - 1 / 99 * ((cL N Y : ℚ) / m) ≤ keep N (wt' X bag) m Y := by
    intro Y
    have hn : ¬ Hg N m Y := fun h' => by
      have : Y ∈ univ.filter (Hg N m) := mem_filter.2 ⟨mem_univ _, h'⟩
      rw [h] at this; simp at this
    have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
    rw [keep, ite_eq_right hn]
    by_cases h' : Z0 N (wt' X bag) Y
    · rw [ite_eq_left h']
      have h2 := (deg_Z0 B N h').2
      have h3 := B.H.hn
      have h4 : (99 / 100 : ℚ) ≤ (cL N Y : ℚ) / m := by
        rw [le_div_iff₀ hM]
        have : (99 * m : ℚ) ≤ 100 * cL N Y := by exact_mod_cast (by omega : 99 * m ≤ 100 * cL N Y)
        linarith
      linarith
    · rw [ite_eq_right h']; linarith
  have h2 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset N.P)) => h1 Y
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div] at h2
  have h3 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
    exact_mod_cast sum_l_le B.H.card3 N
  have h4 := div_le_div_of_nonneg_right h3 hM.le
  have h5 : (0 : ℚ) ≤ (∑ Y : N.P, (cL N Y : ℚ)) / m := by positivity
  linarith

/-- **The numbers of the huge parts.** -/
theorem numbers : m ≤ 75 * (hA N X m).card ∧
    49 * (m * (hA N X m).card) + 46 * (hF N m).card + 100 * (hN N m).card ≤
      98 * (hF N m).card + 46 * (hG N (wt' X bag) m).card + 50 * (4 * r + 2 * S + 2000) * m ∧
    ((hA N X m).filter fun p => wt' X bag (bag p) = 1).card ≤ 4 * r + 2 * S + 2000 ∧
    (hA N X m).card ≤ 2 * e + 6 * S + (4 * r + 2 * S + 2000) ∧
    2 * (hF N m).card ≤ m * (hA N X m).card := by
  have hM := B.mpos
  set w : V → ℕ := wt' X bag with hw
  have acc : 1 + ∑ Y : N.P, keep N w m Y ≤ 0 := account B.H N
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
  set zl := ∑ Y ∈ univ.filter (Z0 N w), ((cL N Y : ℚ) / m - 1) with hzl
  have hzl0 : -(2 * r : ℚ) ≤ zl := by
    have h2 := loss_Z0 B N
    have h3 : (∑ Y ∈ univ.filter (Z0 N w), (m : ℚ)) ≤
        ∑ Y ∈ univ.filter (Z0 N w), (cL N Y : ℚ) + 2 * r * m := by exact_mod_cast h2
    have h4 : zl * m = ∑ Y ∈ univ.filter (Z0 N w), (cL N Y : ℚ) -
        ∑ Y ∈ univ.filter (Z0 N w), (m : ℚ) := by
      rw [hzl, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun Y _ => by field_simp
    exact le_of_mul_le_mul_right (by rw [h4]; linarith) hM
  have h1 : (ka : ℚ) - 2 * HH.card - qa / m - ta / m / 100 + 23 / 50 * (la / m) +
      na / m + zl ≤ ∑ Y, keep N w m Y := by
    have h2 : ∀ Y, (if Hg N m Y then (sz N Y : ℚ) - 2 - (cQ N Y : ℚ) / m -
        (tt N Y : ℚ) / m / 100 else 0) + (if ¬ Z0 N w Y then 23 / 50 * ((cL N Y : ℚ) / m) else 0) +
        (if ¬ Hg N m Y then (cQ N Y : ℚ) / m else 0) +
        (if Z0 N w Y then (cL N Y : ℚ) / m - 1 else 0) ≤ keep N w m Y := by
      intro Y
      have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
      rw [keep]
      by_cases h : Hg N m Y
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_not.2 h),
          ite_eq_left (fun h' => hZH h' h), ite_eq_right (fun h' => hZH h' h)]
        linarith
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_left h]
        by_cases h' : Z0 N w Y
        · rw [ite_eq_right (not_not.2 h'), ite_eq_left h', ite_eq_left h']; linarith
        · rw [ite_eq_left h', ite_eq_right h', ite_eq_right h']; linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun Y _ => h2 Y)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
      ← sum_filter, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_div, ← sum_div, ← sum_div, ← sum_div, ← sum_div]
    simp only [hka, hqa, hta, hla, hna]
    push_cast; ring
  -- there is a huge part, and huge parts are huge
  have hhuge : ∀ Y ∈ HH, m ≤ 120 * sz N Y := by
    intro Y hY
    obtain ⟨h2, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_cod B.H N Y
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    rw [hk] at h3 h4 ⊢
    rw [show 3 + k - 2 = k + 1 by omega] at h3
    rw [show 3 + k - 1 = k + 2 by omega] at h4
    by_contra hcon
    push Not at hcon
    have h5 : 120 * (3 + k) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hcon.le
    have e3 : (3 + k) * ((k + 2) * 16) = 16 * (k * k) + 80 * k + 96 := by ring
    have e4 : 120 * (3 + k) * (k + 1) = 120 * (k * k) + 480 * k + 360 := by ring
    omega
  have hHne : HH.Nonempty := huge_ne B N
  have hK1 : m ≤ 120 * ka := by
    obtain ⟨Y, hY⟩ := hHne
    refine (hhuge Y hY).trans (Nat.mul_le_mul_left _ ?_)
    exact single_le_sum (f := fun Y => sz N Y) (fun _ _ => Nat.zero_le _) hY
  have hH1 : HH.card * m ≤ 120 * ka := by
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
  have hw1 : ∀ x, 1 ≤ w x ∧ w x ≤ 4 := B.H.w14
  have b2 : A.card ≤ ka + (e + 3 * S) := by
    refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ 𝓢)).trans B.c2) _)
    rw [eA, eK, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := hw1 x; change w x ≤ 1 + (w x - 1); omega
  set sa := (𝓢.filter fun x => w x = 1).card with hsa
  have b3 : A.card + sa ≤ 2 * ka + 2 * S := by
    refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ 𝓢)).trans B.c3) _)
    rw [eA, eK, hsa, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := hw1 x
    change w x + _ ≤ 2 * 1 + (w x - 2)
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
  have h8 : (hG N w m).card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  -- units
  have c1 : (m : ℚ) ≤ 120 * ka := by exact_mod_cast hK1
  have c2 : (HH.card * m : ℚ) ≤ 120 * ka := by exact_mod_cast hH1
  have c3 : (2 * qa + ta : ℚ) ≤ m * A.card := by exact_mod_cast hdeg
  have c4 : (A.card : ℚ) ≤ ka + (e + 3 * S) := by exact_mod_cast b2
  have c5 : (A.card + sa : ℚ) ≤ 2 * ka + 2 * S := by exact_mod_cast b3
  have c6 : (e : ℚ) ≤ 3 * m := by exact_mod_cast B.he
  have c7 : (300 * (4 * r + 2 * S + 2000) : ℚ) ≤ m := by exact_mod_cast B.hrS
  have c8 : (100 * S : ℚ) ≤ m := by exact_mod_cast B.hS
  have r0 : (0 : ℚ) ≤ r := by positivity
  have S0 : (0 : ℚ) ≤ S := by positivity
  have acc2 : (ka : ℚ) - 2 * HH.card - qa / m - ta / m / 100 + 23 / 50 * (la / m) + na / m -
      2 * r ≤ 0 := by linarith
  obtain ⟨r1, r2, r3, r4⟩ := units_a (k := ka / m) (h := HH.card / m) (q := qa / m / m)
    (t := ta / m / m) (l := la / m / m) (ν := na / m / m) (a := A.card / m) (e := e / m)
    (s := sa / m) (d := 1 / m) (D := 2 * r / m) (y := 3 * S / m) (z := 2 * S / m)
    (by positivity) (by positivity) (by positivity)
    (by rw [div_le_iff₀ hM]; linarith)
    (by
      have : (2 * (2 * r / m) + 2 * S / m + 2000 * (1 / m) : ℚ) = (4 * r + 2 * S + 2000) / m := by
        ring
      rw [this, div_le_iff₀ hM]; linarith)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [div_le_iff₀ hM]; exact c6)
    (by
      have : (ka / m - 2 * (HH.card / m) - qa / m / m - ta / m / m / 100 +
        23 / 50 * (la / m / m) + na / m / m - 2 * r / m : ℚ) = (ka - 2 * HH.card - qa / m -
          ta / m / 100 + 23 / 50 * (la / m) + na / m - 2 * r) / m := by ring
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg acc2 hM.le)
    (by
      rw [div_le_iff₀ hM]
      have e3 : (120 * (ka / m) * (1 / m) * m : ℚ) = 120 * ka / m := by field_simp
      rw [e3, le_div_iff₀ hM]; exact c2)
    (by rw [← mul_div_assoc, le_div_iff₀ hM]; linarith)
    (by
      have : (2 * (qa / m / m) + ta / m / m : ℚ) = (2 * qa + ta) / m / m := by ring
      rw [this, div_le_div_iff_of_pos_right hM, div_le_iff₀ hM]; linarith)
    (by rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hM]; exact c4)
    (by rw [← add_div, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hM]; exact c5)
  have eX : (2 * (2 * r / m) + 2 * S / m + 2000 * (1 / m) : ℚ) = (4 * r + 2 * S + 2000) / m := by
    ring
  rw [eX] at r2 r3 r4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hM, one_mul] at r1
    exact_mod_cast r1
  · have h9 : (49 * (m * A.card) + 46 * la + 100 * na : ℚ) ≤
        98 * qa + 50 * (4 * r + 2 * S + 2000) * m := by
      have h10 := mul_le_mul_of_nonneg_right r2 (mul_pos hM hM).le
      have e3 : ((49 * (A.card / m - 2 * (qa / m / m)) + 46 * (la / m / m) + 100 * (na / m / m)) *
          (m * m) : ℚ) = 49 * (m * A.card) - 98 * qa + 46 * la + 100 * na := by field_simp; ring
      have e4 : (50 * ((4 * r + 2 * S + 2000) / m) * (m * m) : ℚ) =
          50 * (4 * r + 2 * S + 2000) * m := by field_simp
      linarith
    have h9' : 49 * (m * A.card) + 46 * la + 100 * na ≤
        98 * qa + 50 * (4 * r + 2 * S + 2000) * m := by exact_mod_cast h9
    omega
  · rw [div_le_div_iff_of_pos_right hM] at r3
    exact b5.trans (by exact_mod_cast r3)
  · have h9 : (A.card : ℚ) ≤ 2 * e + 6 * S + (4 * r + 2 * S + 2000) := by
      have e3 : (2 * (e / m) + 2 * (3 * S / m) + (4 * r + 2 * S + 2000) / m : ℚ) =
          (2 * e + 6 * S + (4 * r + 2 * S + 2000)) / m := by ring
      rw [e3, div_le_div_iff_of_pos_right hM] at r4
      exact r4
    exact_mod_cast h9
  · rw [← e1]; omega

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
lemma gz_big (d : P) {z : P} (hz : z ∈ zS N X bag) :
    m ≤ gz (hG N (wt' X bag) m) (zz X bag N d) z + nz' N m z + lo z := by
  obtain ⟨-, hzX, hZ⟩ := mem_filter.1 hz
  have h3 := B.deg z hzX
  have h4 : (univ.filter fun t' => z ∈ tr t') ⊆
      ((hG N (wt' X bag) m).filter fun t' => zz X bag N d t' = z) ∪
        (hN N m).filter fun t' => z ∈ tr t' := by
    intro t' ht'
    have ht' := (mem_filter.1 ht').2
    have ho : outer N (wt' X bag) t' z := ⟨ht', hZ⟩
    obtain ⟨Y, hY⟩ := hosted B N ho
    by_cases h : Hg N m Y
    · have h5 : t' ∈ hG N (wt' X bag) m :=
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, _, ho⟩
      exact mem_union_left _ (mem_filter.2 ⟨h5, outer_unique B N hY (zz_outer N d h5) ho⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, ht'⟩)
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  simp only [gz, nz']; omega

lemma zz_spec (d : P) : ∀ t ∈ hG N (wt' X bag) m,
    zz X bag N d t ∈ tr t ∧ zz X bag N d t ∉ hA N X m := fun t ht =>
  ⟨(zz_outer N d ht).1, fun h => by
    have h1 := (zz_outer N d ht).2.1
    have h2 := (mem_filter.1 h).2.2.1
    omega⟩

lemma zz_mem (d : P) : ∀ t ∈ hG N (wt' X bag) m, zz X bag N d t ∈ zS N X bag := fun t ht =>
  mem_filter.2 ⟨mem_univ _, B.avoid t _ (zz_outer N d ht).1, (zz_outer N d ht).2⟩

/-- **The huge parts have almost `4m` points**, if two points of a line have few common
neighbours. -/
theorem numbers_four {L : ℕ} (hLn : L ≤ n) (hn : 20000 * n ≤ m)
    (hX : 50000 * (4 * r + 2 * S + 2000) ≤ m)
    (hL : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → (com tr p q).card ≤ L) :
    3999 * m ≤ 1000 * (hA N X m).card := by
  have hM := B.mpos
  obtain ⟨n1, n2, -, n6, n7⟩ := numbers B N
  have hd0 : ∃ d : P, d ∈ hA N X m := by
    refine card_pos.1 ?_
    have := B.H.hm
    omega
  obtain ⟨d, -⟩ := hd0
  have h6 := six B.Γ (host_hF B N) (filter_subset _ _) (zz_spec B N d) hL (zz_mem B N d)
    (sum_nz' B N) (l := n) (fun t ht => (gz_big B N d (zz_mem B N d t ht)).trans
      (Nat.add_le_add_left (B.lo_le _ (mem_filter.1 (zz_mem B N d t ht)).2.1) _))
  set A := (hA N X m).card
  set F := (hF N m).card
  set Gd := (hG N (wt' X bag) m).card
  set ν := (hN N m).card
  have hgq : Gd ≤ F := card_le_card (filter_subset _ _)
  have c1 : (m : ℚ) ≤ 75 * A := by exact_mod_cast n1
  have c2 : (49 * (m * A) + 46 * F + 100 * ν : ℚ) ≤
      98 * F + 46 * Gd + 50 * (4 * r + 2 * S + 2000) * m := by exact_mod_cast n2
  have c5 : (Gd : ℚ) ≤ F := by exact_mod_cast hgq
  have c6 : (2 * F : ℚ) ≤ m * A := by exact_mod_cast n7
  have c7 : (L : ℚ) ≤ n := by exact_mod_cast hLn
  have c8 : (A : ℚ) ≤ 2 * (3 * m) + 6 * S + (4 * r + 2 * S + 2000) := by
    refine le_trans (by exact_mod_cast n6 : (A : ℚ) ≤ 2 * e + 6 * S + (4 * r + 2 * S + 2000)) ?_
    have : (e : ℚ) ≤ 3 * m := by exact_mod_cast B.he
    linarith
  have c9 : (50000 * (4 * r + 2 * S + 2000) : ℚ) ≤ m := by exact_mod_cast hX
  have c10 : (20000 * n : ℚ) ≤ m := by exact_mod_cast hn
  have r0 : (0 : ℚ) ≤ r := by positivity
  have S0 : (0 : ℚ) ≤ S := by positivity
  have hmm := mul_pos hM hM
  have u : ∀ x : ℚ, x / m / m * (m * m) = x := fun x => by field_simp
  have u1 : ∀ x : ℚ, x / m * (m * m) = x * m := fun x => by field_simp
  have key := units_b (q := F / m / m) (g := Gd / m / m) (l := (F - Gd) / m / m) (ν := ν / m / m)
    (a := A / m) (η := n / m) (X := (4 * r + 2 * S + 2000) / m)
    (by rw [div_le_iff₀ hM]; linarith) (by rw [div_le_iff₀ hM]; linarith) (by positivity)
    (by rw [← mul_div_assoc, le_div_iff₀ hM]; linarith) (by positivity)
    (div_nonneg (div_nonneg (sub_nonneg.2 c5) hM.le) hM.le)
    (le_of_mul_le_mul_right (by rw [mul_assoc, u, u1]; linarith) hmm)
    (by
      refine le_of_mul_le_mul_right ?_ hmm
      have e3 : ((49 * (A / m - 2 * (F / m / m)) + 46 * ((F - Gd) / m / m) + 100 * (ν / m / m)) *
          (m * m) : ℚ) = 49 * (m * A) - 98 * F + 46 * (F - Gd) + 100 * ν := by
        field_simp; ring
      have e4 : (50 * ((4 * r + 2 * S + 2000) / m) * (m * m) : ℚ) =
          50 * (4 * r + 2 * S + 2000) * m := by field_simp
      rw [e3, e4]; linarith)
    (le_of_eq (by ring))
    (by
      refine le_of_mul_le_mul_right ?_ (mul_pos hmm hM)
      have r1 : (2 * (Gd / m / m) * (1 - n / m) - 2 * (ν / m / m) + 2 * (Gd / m / m) +
          2 * (F / m / m) - A / m) * (m * m * m : ℚ) =
          2 * Gd * (m - n) - 2 * m * ν + 2 * m * Gd + 2 * m * F - m * m * A := by field_simp
      have r2 : (Gd / m / m * (A / m + 3 * (n / m))) * (m * m * m : ℚ) = Gd * (A + 3 * n) := by
        field_simp
      rw [r1, r2]
      refine h6.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ hM] at key
  exact_mod_cast key

end DenseSharp
