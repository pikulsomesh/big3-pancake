import ReflFine.Blocks

/-! Every block is paid by its parts. -/

namespace ReflFine

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open Classical

lemma num_cut {m L k : ℕ} (hm : 85 ≤ m) (hL : 18 * L + 21 ≤ m) (hk : k = (m - 3) / 5) :
    (2 * (2 * m + 2 + 2 * L + 64 + (L + 8) * m) + k * (k + L) : ℚ) ≤ k * (2 * m) ∧
    (2 * (2 * m + 2 + 2 * L) + 2 * (m * m) / 9 + k * (k + L) : ℚ) ≤ k * (2 * m) := by
  obtain ⟨r, hr, hr4⟩ : ∃ r, m = 5 * k + 3 + r ∧ r ≤ 4 := ⟨m - 5 * k - 3, by omega, by omega⟩
  have e : (m : ℚ) = 5 * k + 3 + r := by exact_mod_cast hr
  have r0 : (0 : ℚ) ≤ r := by positivity
  have r4 : (r : ℚ) ≤ 4 := by exact_mod_cast hr4
  have hk16 : 16 ≤ k := by omega
  have k16 : (16 : ℚ) ≤ k := by exact_mod_cast hk16
  have hL' : (18 * L + 21 : ℚ) ≤ 5 * k + 3 + r := by rw [← e]; exact_mod_cast hL
  have hL0 : (0 : ℚ) ≤ L := by positivity
  clear hL hk hr hm
  rw [e]
  by_cases h : L ≤ 3
  · have h' : (L : ℚ) ≤ 3 := by exact_mod_cast h
    constructor
    · interval_cases r <;> push_cast <;> nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 k16),
        mul_nonneg (sub_nonneg.2 k16) (sub_nonneg.2 k16)]
    · interval_cases r <;> push_cast <;> nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 k16),
        mul_nonneg (sub_nonneg.2 k16) (sub_nonneg.2 k16)]
  · have h4 : (4 : ℚ) ≤ L := by exact_mod_cast (by omega : 4 ≤ L)
    have h5 : (90 : ℚ) ≤ 5 * k + r := by linarith
    have hk18 : (18 : ℚ) ≤ k := by
      have : (17 : ℚ) < k := by linarith
      exact_mod_cast this
    have h6 := mul_nonneg (sub_nonneg.2 hL') (show (0 : ℚ) ≤ k - 18 by linarith)
    have h7 := mul_nonneg (sub_nonneg.2 hk18) (sub_nonneg.2 hk18)
    constructor
    · interval_cases r <;> push_cast at * <;> nlinarith
    · interval_cases r <;> push_cast at * <;> nlinarith

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

/-- The sizes of single bags. -/
lemma one_pts (Y : N.P) (h : sz N Y = 1) :
    (pts N Y).card ≤ 2 + 2 * cn N L M₀ M₁ P₀ Y 0 + cn N L M₀ M₁ P₀ Y 1 := by
  have h1 := (sizes H N Y).1
  have h2 := sz_eq H N Y
  rw [Fin.sum_univ_five, h] at h2
  have h3 : (pts N Y).card ≤ 2 * cn N L M₀ M₁ P₀ Y 2 + 2 * cn N L M₀ M₁ P₀ Y 3 +
      3 * cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 + 4 * cn N L M₀ M₁ P₀ Y 0 := by exact_mod_cast h1
  omega

/-- The points in single bags. -/
lemma pts_S (S : Finset N.P) (hS : ∀ Y ∈ S, sz N Y = 1) :
    (univ.filter fun p => pa N p ∈ S).card + 2 ≤ 2 * S.card + 2 + L ∧
    (univ.filter fun p => pa N p ∈ S).card ≤ 3 * S.card + 1 := by
  have e : (univ.filter fun p => pa N p ∈ S).card = ∑ Y ∈ S, (pts N Y).card := by
    rw [card_eq_sum_card_fiberwise (f := pa N) (t := S) fun p hp => by simpa using hp]
    refine sum_congr rfl fun Y hY => ?_
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and, mem_pts]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
  have h1 := sum_le_sum fun Y hY => one_pts H N Y (hS Y hY)
  have h0 : ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 ≤ 1 :=
    (sum_le_sum_of_subset (subset_univ S)).trans ((sum_cn N 0).le.trans gc0)
  have h2 : ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 1 ≤ gc tr bag L M₀ M₁ P₀ 1 :=
    (sum_le_sum_of_subset (subset_univ S)).trans (sum_cn N 1).le
  have h3 := gc1 H
  have h4 : ∑ Y ∈ S, (2 * cn N L M₀ M₁ P₀ Y 0 + cn N L M₀ M₁ P₀ Y 1) ≤
      S.card + ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_le_sum fun Y hY => ?_
    have h5 := sz_eq H N Y
    rw [Fin.sum_univ_five, hS Y hY] at h5
    omega
  rw [← e] at h1
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1 h4
  omega

/-- The single bags pay, if they have few points. -/
lemma pay_small {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m C N B Y (x Y)) {t : ℚ} (ht : t ≤ m)
    (h1 : (205 / 100 : ℚ) * ((univ.filter fun p => pa N p ∈ S).card + e - 1) ≤ t)
    (h3 : (308 / 100 : ℚ) * ((univ.filter fun p => pa N p ∈ S).card + e - 3) ≤ t) (_ : S.Nonempty) :
    (S.card - 1 : ℚ) * (m - t) ≤ ∑ Y ∈ S, x Y := by
  have hm : (85 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  set A := univ.filter fun p => pa N p ∈ S with hA
  have hx0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have key : ∀ Y ∈ S.erase (pa N P₀), m - t ≤ x Y := by
    intro Y hY
    obtain ⟨hne, hY⟩ := mem_erase.1 hY
    have hC : ∀ p ∈ pts N Y, p ∉ C := by
      intro p hp hC
      rw [← H.fC] at hC
      exact hne (by rw [← (mem_pts N).1 hp, pa, pa, mem_fb.1 hC])
    have hT := T_small H N hSO hO hY
    rw [← hA] at hT
    have hsub : pts N Y ⊆ A := fun p hp =>
      mem_filter.2 ⟨mem_univ _, by rw [(mem_pts N).1 hp]; exact hY⟩
    have hle : ((pts N Y).card : ℚ) ≤ A.card := by exact_mod_cast card_le_card hsub
    have he : (0 : ℚ) ≤ e := by positivity
    have hb : (pts N Y).card ≤ 3 ∧ 1 ≤ (pts N Y).card := by
      obtain ⟨v, hv, e⟩ := single H N (hS Y hY)
      rw [e]
      refine ⟨fb_card' H fun h => ?_, (fb_card H v).2⟩
      refine hC P₀ ?_ H.h0
      rw [e, kd_zero h]; exact mem_fb.2 rfl
    have s1 := ((hx Y (hSB hY)).one (hS Y hY)).2.1
    have s2 := (hx Y (hSB hY)).one' (hS Y hY) hC
    have hT0 : (0 : ℚ) ≤ cT N B Y := by positivity
    have hr : (m / (2 * m - 4) : ℚ) ≤ 513 / 1000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hr' := mul_le_mul_of_nonneg_right hr hT0
    rcases (by omega : (pts N Y).card = 1 ∨ (pts N Y).card = 2 ∨ (pts N Y).card = 3) with h | h | h
    · rw [h] at hT hle; push_cast at hT hle; linarith
    · have := s2 (by omega)
      rw [h] at hT hle; push_cast at hT hle; linarith
    · have := s2 (by omega)
      rw [h] at hT hle; push_cast at hT hle; linarith
  have h4 : (S.card - 1 : ℚ) ≤ (S.erase (pa N P₀)).card := by
    have := pred_card_le_card_erase (s := S) (a := pa N P₀)
    have h5 : S.card ≤ (S.erase (pa N P₀)).card + 1 := by omega
    have : (S.card : ℚ) ≤ (S.erase (pa N P₀)).card + 1 := by exact_mod_cast h5
    linarith
  calc (S.card - 1 : ℚ) * (m - t) ≤ (S.erase (pa N P₀)).card * (m - t) :=
        mul_le_mul_of_nonneg_right h4 (by linarith)
    _ ≤ ∑ Y ∈ S.erase (pa N P₀), x Y := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum key
    _ ≤ ∑ Y ∈ S, x Y :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun Y hY _ => hx0 Y hY

/-- **The blocks are paid.** -/
lemma pay {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m C N B Y (x Y)) :
    (m : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (85 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
      unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (m : ℚ) * (B.card - wt B.card) ≤ 2 * m := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y := fun Y => by positivity
  have hm9 : (0 : ℚ) ≤ 9 / m := by positivity
  have hO6 : ∀ Y ∈ O, (m : ℚ) - 8 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      have := mul_nonneg hm9 (hT0 Y)
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have hOs : (m - 8 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  rw [hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  by_cases hbb : O.card = 2 ∧ ∀ Y ∈ O, 3 ≤ sz N Y
  · have h1 : (m : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      have := (hx Y (hOB hY)).three (hbb.2 Y hY)
      have := mul_nonneg hm9 (hT0 Y)
      linarith
    rw [hbb.1] at h1; push_cast at h1
    linarith
  -- two parts with more than one bag and an odd number of parts
  by_cases hodd : O.card = 2 ∧ B.card % 2 = 1
  · obtain ⟨h0, h1⟩ := hodd
    rcases hδ with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h]; rw [h0] at hOs; push_cast at hOs; linarith
    · omega
  have two7 : ∀ Z, sz N Z = 2 → (pts N Z).card ≤ 7 := fun Z h => by
    have h1 := two_pts H N Z h
    have h2 := sz_eq H N Z
    have h3 := cn0 H N Z
    rw [Fin.sum_univ_five, h] at h2
    omega
  have hO2 : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ 7 := by
    by_cases h : O.card ≤ 1
    · exact Or.inl h
    right
    have h2 : O.card = 2 := by omega
    by_contra hc
    push Not at hc
    refine hbb ⟨h2, fun Y hY => (h23 Y hY).resolve_left fun h => ?_⟩
    have := hc Y hY h2
    have := two7 Y h
    omega
  obtain ⟨p1, p2⟩ := pts_S H N S hS
  have hLJ := gc1 H
  have hSne : S.Nonempty := card_pos.1 (by omega)
  by_cases hbig : (m - 3) / 5 ≤ (univ.filter fun p => pa N p ∈ S).card
  · -- many lines cross
    have h1 := H.cut ((m - 3) / 5) _ (by have := H.hm; omega)
      (by have := H.hm; have := H.hL; omega) hbig (not_all H N hB' hSB hS)
    change _ ≤ 2 * crs tr (univ.filter fun p => pa N p ∈ S) + _ at h1
    have h2 := cut_us H N hSO
    obtain ⟨n1, n2⟩ := num_cut H.hm H.hL rfl
    have h3 : (cC N B S : ℚ) ≤ 4 * ∑ Y ∈ S, x Y := by
      have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
        simp only [cC, cT]
        rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [zero_add]
        · rw [sum_const_zero, add_zero]
      have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
        rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
      rw [h2', mul_sum]
      exact sum_le_sum fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).2.2
    have h1' : (((m - 3) / 5 : ℕ) * (2 * m) : ℚ) ≤ 2 * crs tr (univ.filter fun p => pa N p ∈ S) +
        ((m - 3) / 5 : ℕ) * (((m - 3) / 5 : ℕ) + L) := by exact_mod_cast h1
    have h2' : (crs tr (univ.filter fun p => pa N p ∈ S) : ℚ) ≤ 2 * m + 2 + 2 * L +
        (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) := by exact_mod_cast h2
    set s := ∑ Y ∈ S, x Y
    have k1 : (64 + (L + 8) * m : ℚ) ≤ 4 * s + ∑ Y ∈ O, (cT N B Y : ℚ) := by linarith
    have k2 : (m * m / 9 : ℚ) ≤ 4 * s + ∑ Y ∈ O, (cT N B Y : ℚ) := by linarith
    clear h1 h2 h1' h2' n1 n2 h3
    have hTm : ∀ Y, (cT N B Y : ℚ) ≤ m * (pts N Y).card := fun Y =>
      le_trans (by exact_mod_cast cT_le N B Y) (ct_le H N Y)
    have m0 : (0 : ℚ) < m := by linarith
    have hL0 : (0 : ℚ) ≤ L := by positivity
    have hLm : (0 : ℚ) ≤ L * m := by positivity
    have h9 : (9 / m : ℚ) ≤ 1 / 4 := by rw [div_le_iff₀ m0]; linarith
    have h9s : (9 / m : ℚ) * (4 * s) ≤ s := by nlinarith
    have h5 : ∀ Z ∈ O, 3 ≤ sz N Z → (m : ℚ) + 9 / m * cT N B Z ≤ x Z := fun Z hZ h =>
      (hx Z (hOB hZ)).three h
    have h7 : ∀ Z, sz N Z = 2 → (cT N B Z : ℚ) ≤ (L + 4) * m := fun Z h => by
      have h1 := two_pts H N Z h
      have h2 := cn0 H N Z
      have h3 := cn1 H N Z
      have h4 : ((pts N Z).card : ℚ) ≤ L + 4 := by exact_mod_cast (by omega : (pts N Z).card ≤ L + 4)
      have := mul_le_mul_of_nonneg_left h4 m0.le
      have := hTm Z
      linarith
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · rw [card_eq_zero.1 h0, sum_empty] at k1 ⊢
      linarith
    · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
      rw [sum_singleton] at k1 k2 ⊢
      rcases h23 Z (by simp) with h | h
      · have l1 := (hx Z (hOB (by simp))).two h
        have l2 := h7 Z h
        linarith
      · have l1 := h5 Z (by simp) h
        have l2 := mul_le_mul_of_nonneg_left k2 hm9
        have l3 : (9 / m : ℚ) * (m * m / 9) = m := by field_simp
        linarith
    · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
      rw [sum_pair hne] at k1 k2 ⊢
      have mix : ∀ Z Z', Z' ∈ ({Z₁, Z₂} : Finset N.P) → Z ∈ ({Z₁, Z₂} : Finset N.P) → sz N Z = 2 → 3 ≤ sz N Z' →
          (64 + (L + 8) * m : ℚ) ≤ 4 * s + (cT N B Z + cT N B Z') → (2 * m : ℚ) ≤ s + (x Z + x Z') := by
        intro Z Z' hZ' hZ h h' k
        have l1 := (hx Z (hOB hZ)).two h
        have l2 := h7 Z h
        have l3 := h5 Z' hZ' h'
        have l4 : (4 * m : ℚ) ≤ 4 * s + cT N B Z' := by linarith
        have l5 := mul_le_mul_of_nonneg_left l4 hm9
        have l6 : (9 / m : ℚ) * (4 * m) = 36 := by field_simp; norm_num
        linarith
      rcases h23 Z₁ (by simp) with h | h <;> rcases h23 Z₂ (by simp) with h' | h'
      · have l1 := (hx Z₁ (hOB (by simp))).two h
        have l2 := (hx Z₂ (hOB (by simp))).two h'
        have q1 := two_pts H N Z₁ h
        have q2 := two_pts H N Z₂ h'
        have q3 : cn N L M₀ M₁ P₀ Z₁ 0 + cn N L M₀ M₁ P₀ Z₂ 0 ≤ 1 := by
          have := (sum_le_sum_of_subset (f := fun Y => cn N L M₀ M₁ P₀ Y 0)
            (subset_univ {Z₁, Z₂})).trans ((sum_cn N 0).le.trans gc0)
          rwa [sum_pair hne] at this
        have q4 : cn N L M₀ M₁ P₀ Z₁ 1 + cn N L M₀ M₁ P₀ Z₂ 1 ≤ gc tr bag L M₀ M₁ P₀ 1 := by
          have := (sum_le_sum_of_subset (f := fun Y => cn N L M₀ M₁ P₀ Y 1)
            (subset_univ {Z₁, Z₂})).trans (sum_cn N 1).le
          rwa [sum_pair hne] at this
        have q5 : ((pts N Z₁).card + (pts N Z₂).card : ℚ) ≤ L + 8 := by
          exact_mod_cast (by omega : (pts N Z₁).card + (pts N Z₂).card ≤ L + 8)
        have q6 := mul_le_mul_of_nonneg_left q5 m0.le
        have q7 := hTm Z₁
        have q8 := hTm Z₂
        linarith
      · exact hδ2.trans (mix Z₁ Z₂ (by simp) (by simp) h h' k1)
      · have := mix Z₂ Z₁ (by simp) (by simp) h' h (by linarith)
        linarith
      · have k3 := h5 Z₁ (by simp) h
        have l3 := h5 Z₂ (by simp) h'
        have := mul_nonneg hm9 (hT0 Z₁)
        have := mul_nonneg hm9 (hT0 Z₂)
        linarith
  · -- few points in single bags
    push Not at hbig
    have hα : 5 * (univ.filter fun p => pa N p ∈ S).card + 8 ≤ m := by have := H.hm; omega
    have hα' : (5 * (univ.filter fun p => pa N p ∈ S).card + 8 : ℚ) ≤ m := by exact_mod_cast hα
    have hmL : (18 * L + 21 : ℚ) ≤ m := by exact_mod_cast H.hL
    have p1' : ((univ.filter fun p => pa N p ∈ S).card : ℚ) ≤ 2 * S.card + L := by
      exact_mod_cast (by omega : (univ.filter fun p => pa N p ∈ S).card ≤ 2 * S.card + L)
    have p2' : ((univ.filter fun p => pa N p ∈ S).card : ℚ) ≤ 3 * S.card + 1 := by exact_mod_cast p2
    have hmain := fun (e : ℕ) he t => pay_small (e := e) H N hSO hS he x hx (t := t)
    set α : ℚ := (((univ.filter fun p => pa N p ∈ S).card : ℕ) : ℚ) with hαd
    have hα0 : 0 ≤ α := by positivity
    have sn : ∀ n : ℕ, n ≤ S.card → (n : ℚ) ≤ S.card := fun n h => by exact_mod_cast h
    have mono : ∀ (n : ℕ) (t : ℚ), n + 1 ≤ S.card → t ≤ m → (S.card - 1 : ℚ) * (m - t) ≤ ∑ Y ∈ S, x Y →
        n * (m - t) ≤ ∑ Y ∈ S, x Y := by
      intro n t h1 h2 h3
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) h3
      have := sn _ h1
      push_cast at this; linarith
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · have hO0 : ∑ Y ∈ O, x Y = 0 := by rw [card_eq_zero.1 h0, sum_empty]
      rw [hO0, add_zero]
      rcases (by omega : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 ∨ S.card = 6 ∨ 7 ≤ S.card) with h | h | h | h | h
      · rw [h] at p2'; push_cast at p2'
        have := mono 2 24 (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) 24 (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        rcases hδ with ⟨h1, -⟩ | ⟨-, h1⟩
        · rw [h1]; push_cast at this; linarith
        · omega
      · rw [h] at p2' p1'; push_cast at p2' p1'
        have := mono 3 (m / 3) (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) (m / 3) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith
      · rw [h] at p2' p1'; push_cast at p2' p1'
        have := mono 4 (m / 2) (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) (m / 2) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith
      · rw [h] at p2' p1'; push_cast at p2' p1'
        have := mono 5 (3 * m / 5) (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) (3 * m / 5) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith
      · have := mono 6 (2 * m / 3) (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) (2 * m / 3) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith
    · rw [h0] at hOs; push_cast at hOs
      rcases (by omega : S.card = 2 ∨ S.card = 3 ∨ 4 ≤ S.card) with h | h | h
      · rw [h] at p2'; push_cast at p2'
        have := mono 1 24 (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) 24 (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        rcases hδ with ⟨h1, -⟩ | ⟨-, h1⟩
        · rw [h1]; push_cast at this; linarith
        · omega
      · rw [h] at p2'; push_cast at p2'
        have := mono 2 24 (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) 24 (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith
      · have := mono 3 (62 * m / 100) (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) (62 * m / 100)
          (by linarith) (by push_cast; linarith) (by push_cast; linarith) hSne)
        rcases (by omega : S.card = 4 ∨ 5 ≤ S.card) with h' | h'
        · rcases hδ with ⟨h1, -⟩ | ⟨-, h1⟩
          · rw [h1]; push_cast at this; linarith
          · omega
        · have := mono 4 (62 * m / 100) (by omega) (by linarith) (hmain 0 (Or.inl (by omega)) (62 * m / 100)
            (by linarith) (by push_cast; linarith) (by push_cast; linarith) hSne)
          push_cast at this; linarith
    · rw [h0] at hOs; push_cast at hOs
      have hS2 : 2 ≤ S.card := by omega
      rcases (by omega : S.card = 2 ∨ S.card = 3 ∨ 4 ≤ S.card) with h | h | h
      · rw [h] at p2'; push_cast at p2'
        have := mono 1 36 (by omega) (by linarith) (hmain 7 hO2 36 (by linarith)
          (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith
      · omega
      · have := mono 3 (80 * m / 100) (by omega) (by linarith) (hmain 7 hO2 (80 * m / 100)
          (by linarith) (by push_cast; linarith) (by push_cast; linarith) hSne)
        push_cast at this; linarith

end

end ReflFine
