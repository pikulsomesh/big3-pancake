import ReflTiny.Sums
import ReflTiny.Mid

/-! Every block is paid by its parts. -/

namespace ReflTiny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

lemma num_tiny {m L W : ℕ} (h : Ok m L W) :
    2 * (8 * m + 16) + (2 * (L + 1) * m + 18 + 4 * L) + kk m L * (kk m L + L) ≤ kk m L * (2 * m) ∧
    2 * (W * m) + (2 * (L + 1) * m + 18 + 4 * L) + kk m L * (kk m L + L) ≤ kk m L * (2 * m) := by
  rcases h with ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ <;>
    interval_cases m <;> norm_num [kk]

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

/-- **The blocks are paid.** -/
lemma pay {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Sh tr bag m L W C M₀ M₁ P₀ N B Y (x Y)) :
    (m : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (41 : ℚ) ≤ m := (nine H).1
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
  have W8 : (8 : ℚ) ≤ W := by exact_mod_cast H.ok.nums.2.2.2.2.1
  have hW0 : (0 : ℚ) ≤ 1 / W := by positivity
  have hO6 : ∀ Y ∈ O, (m : ℚ) - 8 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      have := mul_nonneg hW0 (hT0 Y)
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have hOs : (m - 8 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  rw [hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_left this (show (0 : ℚ) ≤ m - 8 by linarith)
    linarith
  by_cases hbb : O.card = 2 ∧ ∀ Y ∈ O, 3 ≤ sz N Y
  · have h1 : (m : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      have := (hx Y (hOB hY)).three (hbb.2 Y hY)
      have := mul_nonneg hW0 (hT0 Y)
      linarith
    rw [hbb.1] at h1; push_cast at h1
    linarith
  -- two parts with more than one bag and an odd number of parts
  by_cases hodd : O.card = 2 ∧ B.card % 2 = 1
  · obtain ⟨h0, h1⟩ := hodd
    rcases hδ with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h]; rw [h0] at hOs; push_cast at hOs; linarith
    · omega
  by_cases hbig : kk m L ≤ (univ.filter fun p => pa N p ∈ S).card
  swap
  · -- few points in single bags
    push Not at hbig
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · obtain ⟨-, r2, r3⟩ := few_pay H N hSO hS (by omega) x hx hbig
      have hO0 : ∑ Y ∈ O, x Y = 0 := by rw [card_eq_zero.1 h0, sum_empty]
      rw [hO0, add_zero]
      rcases (by omega : S.card = 3 ∨ 4 ≤ S.card) with h | h
      · have := r2 (by omega)
        rcases hδ with ⟨h1, -⟩ | ⟨-, h1⟩
        · rw [h1]; linarith
        · omega
      · exact hδ2.trans (r3 h)
    · obtain ⟨r1, r2, -⟩ := few_pay H N hSO hS (by omega) x hx hbig
      rw [h0] at hOs; push_cast at hOs
      rcases (by omega : S.card = 2 ∨ 3 ≤ S.card) with h | h
      · have := r1 (by omega)
        rcases hδ with ⟨h1, -⟩ | ⟨-, h1⟩
        · rw [h1]; linarith
        · omega
      · have := r2 h
        linarith
    · obtain ⟨Z, hZ, hZ2⟩ : ∃ Z ∈ O, sz N Z = 2 := by
        by_contra hc
        push Not at hc
        exact hbb ⟨h0, fun Y hY => (h23 Y hY).resolve_left (hc Y hY)⟩
      have := few_pay' H N hSO hS hZ h0 hZ2 hdis x hx hbig (by omega)
      rw [h0] at hOs; push_cast at hOs
      linarith
  -- many lines cross
  have hk1 : 1 ≤ kk m L := by
    rcases H.ok with ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ <;>
      norm_num [kk] <;> (try split_ifs) <;> omega
  have hk2 : 3 * kk m L + L ≤ 2 * m := by
    rcases H.ok with ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ | ⟨rfl, rfl, m1, m2⟩ <;>
      norm_num [kk] <;> (try split_ifs) <;> omega
  have hna : kk m L ≤ (univ.filter fun p => pa N p ∈ S)ᶜ.card := by
    by_cases h58 : L = 4 ∧ m ≤ 58
    · have e : kk m L = 19 := by unfold kk; rw [if_neg (by omega), if_pos h58.1, if_pos h58.2]
      rw [e]
      have m51 : 51 ≤ m := by have := H.ok; unfold Ok at this; omega
      refine not_all_mid H N h58.1 m51 h58.2 hB' hSB hS fun Y hY h => ?_
      rw [← hSO] at hY
      rcases mem_union.1 hY with h' | h'
      · exact h'
      · have := hO Y h'; omega
    · exact not_all_old H N h58 hB' hSB hS
  have h1 := H.cut (kk m L) _ hk1 hk2 hbig hna
  change _ ≤ 2 * crs tr (univ.filter fun p => pa N p ∈ S) + _ at h1
  have h2 := cut_us H N hSO
  obtain ⟨n1, n2⟩ := num_tiny H.ok
  have hI : (M₀.card + M₁.card + 6 : ℚ) ≤ 2 * m := by exact_mod_cast H.cM
  have hI0 : (0 : ℚ) ≤ M₀.card + M₁.card := by positivity
  set I : ℚ := M₀.card + M₁.card with hId
  have m0 : (0 : ℚ) < m := by linarith
  have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast H.ok.nums.2.2.1
  -- the counts of the bag `C` and of the bags with a point in both bands
  have c0 : ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ) + ∑ Y ∈ O, (cn N L M₀ M₁ P₀ Y 0 : ℚ) ≤ 1 := by
    rw [← sum_union hdis]
    exact_mod_cast (sum_le_sum_of_subset (subset_univ _)).trans ((sum_cn N 0).le.trans gc0)
  have j0 : ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 1 : ℚ) + ∑ Y ∈ O, (cn N L M₀ M₁ P₀ Y 1 : ℚ) ≤ L - 2 := by
    rw [← sum_union hdis]
    have k : ∑ Y ∈ S ∪ O, cn N L M₀ M₁ P₀ Y 1 ≤ gc tr bag L M₀ M₁ P₀ 1 :=
      (sum_le_sum_of_subset (subset_univ _)).trans (sum_cn N 1).le
    have := gc1 H
    have k2 : (∑ Y ∈ S ∪ O, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) + 2 ≤ L := by
      exact_mod_cast (by omega : ∑ Y ∈ S ∪ O, cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L)
    linarith
  have h3 : (HardCase.cC N B S : ℚ) ≤ 2 * ∑ Y ∈ S, x Y + (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) * (2 * m - I / 2) +
      (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) * m := by
    have h2 : HardCase.cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
      simp only [HardCase.cC, cT]
      rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [zero_add]
      · rw [sum_const_zero, add_zero]
    have h2' : (HardCase.cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
      rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
    rw [h2', mul_sum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).2
  have h1' : (kk m L * (2 * m) : ℚ) ≤ 2 * crs tr (univ.filter fun p => pa N p ∈ S) + kk m L * (kk m L + L) := by
    exact_mod_cast h1
  have h2' : (crs tr (univ.filter fun p => pa N p ∈ S) : ℚ) ≤ I + 8 + 2 * L +
      (HardCase.cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) := by rw [hId]; exact_mod_cast h2
  have n1' : (2 * (8 * m + 16) + (2 * (L + 1) * m + 18 + 4 * L) + kk m L * (kk m L + L) : ℚ) ≤
    kk m L * (2 * m) := by exact_mod_cast n1
  have n2' : (2 * (W * m) + (2 * (L + 1) * m + 18 + 4 * L) + kk m L * (kk m L + L) : ℚ) ≤
    kk m L * (2 * m) := by exact_mod_cast n2
  set s := ∑ Y ∈ S, x Y
  set q := ∑ Y ∈ O, ((cn N L M₀ M₁ P₀ Y 0 : ℚ) * (2 * m - I / 2 + 4) + cn N L M₀ M₁ P₀ Y 1 * m) with hq
  have cj : (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) * (2 * m - I / 2) +
      (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) * m + q ≤ 2 * m - I / 2 + 4 + (L - 2) * m := by
    rw [hq, sum_add_distrib, ← sum_mul, ← sum_mul]
    have a1 := mul_le_mul_of_nonneg_right c0 (show (0 : ℚ) ≤ 2 * m - I / 2 + 4 by linarith)
    have a2 := mul_le_mul_of_nonneg_right j0 m0.le
    have a3 : 0 ≤ ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 0 : ℚ) := by positivity
    linarith
  have R1 : (8 * m + 16 : ℚ) + q ≤ 2 * s + ∑ Y ∈ O, (cT N B Y : ℚ) := by linarith
  have R2 : (W * m : ℚ) + q ≤ 2 * s + ∑ Y ∈ O, (cT N B Y : ℚ) := by linarith
  clear cj n1' n2' h1' h2' h3 n1 n2 h1 h2
  have h5 : ∀ Z ∈ O, 3 ≤ sz N Z → (m : ℚ) + 1 / W * cT N B Z ≤ x Z := fun Z hZ h =>
    (hx Z (hOB hZ)).three h
  have h7 : ∀ Z, sz N Z = 2 → (cT N B Z : ℚ) ≤ 4 * m - 8 +
      (cn N L M₀ M₁ P₀ Z 0 * (2 * m - I / 2 + 4) + cn N L M₀ M₁ P₀ Z 1 * m) := fun Z h => by
    have h1 := two_deg H N h
    have h2 : (cT N B Z : ℚ) ≤ (∑ t, ct N Z t : ℕ) := by exact_mod_cast cT_le N B Z
    rw [← hId] at h1
    linarith
  have q0 : ∀ Z, (0 : ℚ) ≤ cn N L M₀ M₁ P₀ Z 0 * (2 * m - I / 2 + 4) + cn N L M₀ M₁ P₀ Z 1 * m := fun Z =>
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hWi : (1 / W : ℚ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) W8
  have hWs : (1 / W : ℚ) * s ≤ 1 / 8 * s := mul_le_mul_of_nonneg_right hWi hSs
  have hWm : (1 / W : ℚ) * (W * m) = m := by field_simp
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [hq, card_eq_zero.1 h0, sum_empty, sum_empty] at R1
    rw [card_eq_zero.1 h0, sum_empty]
    linarith
  · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
    rw [hq, sum_singleton] at R1 R2
    rw [sum_singleton] at R1 R2 ⊢
    have q0 := q0 Z
    rcases h23 Z (by simp) with h | h
    · have l1 := (hx Z (hOB (by simp))).two h
      have l2 := h7 Z h
      linarith
    · have l1 := h5 Z (by simp) h
      have l2 := mul_le_mul_of_nonneg_left (show (W * m : ℚ) ≤ 2 * s + cT N B Z by linarith) hW0
      linarith
  · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
    rw [hq, sum_pair hne, sum_pair hne] at R1
    rw [sum_pair hne]
    have mix : ∀ Z Z', Z' ∈ ({Z₁, Z₂} : Finset N.P) → Z ∈ ({Z₁, Z₂} : Finset N.P) → sz N Z = 2 → 3 ≤ sz N Z' →
        (4 * m : ℚ) ≤ 2 * s + cT N B Z' → (2 * m : ℚ) ≤ s + (x Z + x Z') := by
      intro Z Z' hZ' hZ h h' k
      have l1 := (hx Z (hOB hZ)).two h
      have l3 := h5 Z' hZ' h'
      have W12 : (W : ℚ) ≤ 12 := by
        rcases H.ok with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
      have W12' : (1 / 12 : ℚ) ≤ 1 / W := one_div_le_one_div_of_le (by linarith) W12
      have := mul_le_mul_of_nonneg_right W12' (hT0 Z')
      linarith
    have q1 := q0 Z₁
    have q2 := q0 Z₂
    rcases h23 Z₁ (by simp) with h | h <;> rcases h23 Z₂ (by simp) with h' | h'
    · have l1 := (hx Z₁ (hOB (by simp))).two h
      have l2 := (hx Z₂ (hOB (by simp))).two h'
      have l3 := h7 Z₁ h
      have l4 := h7 Z₂ h'
      linarith
    · have l3 := h7 Z₁ h
      exact hδ2.trans (mix Z₁ Z₂ (by simp) (by simp) h h' (by linarith))
    · have l3 := h7 Z₂ h'
      have := mix Z₂ Z₁ (by simp) (by simp) h' h (by linarith)
      linarith
    · exact absurd ⟨h0, by
        intro Y hY
        rcases mem_insert.1 hY with rfl | hY
        · exact h
        · rw [mem_singleton.1 hY]; exact h'⟩ hbb

end

end ReflTiny
