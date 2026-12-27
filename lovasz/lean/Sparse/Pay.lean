import Sparse.Parts

/-! Lemma 4 of `SPARSE.md`: every part can pay. -/

namespace Sparse

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v : ℕ}

lemma num_a {m s d q t : ℚ} (hm : 21 ≤ m) (hs : 0 ≤ s) (hd : 0 ≤ d) (h5 : 5 ≤ s + d)
    (h2 : 2 * q + t ≤ 6 * m * s + 12 * (m - 1) * d) (hq : q ≤ 18 * (s + d)) :
    q + t / 4 ≤ 6 * (m - 1) * (s + d - 2) := by
  have e1 := mul_nonneg (by linarith : 0 ≤ m - 21) (by linarith : 0 ≤ s + d - 4)
  have e2 := mul_nonneg (by linarith : 0 ≤ m - 21) hs
  linarith

lemma num_b {m s d q t : ℚ} (hm : 21 ≤ m) (hs : 0 ≤ s) (hd : 0 ≤ d) (h5 : 8 ≤ s + d)
    (h2 : 2 * q + t ≤ 6 * m * s + 12 * (m - 1) * d) (hq : 2 * q ≤ (6 * m + 54) * s + 108 * d) :
    q + t / 4 ≤ 6 * (m - 1) * (s + d - 2) := by
  have e1 := mul_nonneg (by linarith : 0 ≤ m - 21) (by linarith : 0 ≤ s + d - 4)
  linarith

section
variable (H : SysS τ w Z m v) (N : Normal τ)

lemma tw_zero {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : tw N Z B Y = 0 := by
  rw [tw, card_eq_zero, filter_eq_empty_iff]
  rintro t - ⟨h1, x, hx, h2, -⟩
  exact h (h1.2 ((mem_im N).2 ⟨x, hx, h2⟩))

lemma cT_zero {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : cT N B Y = 0 := sum_eq_zero fun t _ => by
  split_ifs with h'
  · exact ct_zero N fun hY => h (h'.2 hY)
  · rfl

lemma tw_sum (Y : N.P) : ∑ B ∈ (big N).filter (fun B => Y ∈ B), tw N Z B Y = ∑ B ∈ big N, tw N Z B Y := by
  rw [sum_filter]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rfl
  · rw [tw_zero N h]

lemma cT_sum {Y : N.P} (h : rr N Y = 0) : ∑ B ∈ big N, cT N B Y = 0 := by
  refine sum_eq_zero fun B hB => cT_zero N fun hY => ?_
  rw [rr, card_eq_zero, filter_eq_empty_iff] at h
  exact h hB hY

/-- the special bags of the part -/
noncomputable def dl (Z : Finset V) (Y : N.P) : ℚ := if (Fz N Z Y).card = 1 then 1 else 0

include H

lemma Fz_le (Y : N.P) : (Fz N Z Y).card ≤ 2 :=
  (card_le_card fun _ hx => (mem_filter.1 hx).2.2).trans H.Z2

lemma deg_part_ge {Y : N.P} (h : ¬ ∃ z ∈ Z, N.π z = Y) :
    sz N Y * (6 * (m - 1)) ≤ ∑ t, ct N Y t := by
  rw [← sum_deg N Y, sz, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun x hx => H.deg_ge x fun h' => h ⟨x, h', (mem_filter.1 hx).2⟩

/-- **Lemma 4.** -/
lemma part_pay (Y : N.P) : ∑ B ∈ (big N).filter (fun B => Y ∈ B), pay N Z m B Y ≤
    6 * (m - 1) * ((sz N Y : ℚ) - 2 + rr N Y) + cL N Y - cQ N Y + 6 * (m - 1) * dl N Z Y := by
  have hm : (21 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hm1 : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by have := H.hm; omega)]; simp
  obtain ⟨s, d, h0, h1, h2, h3, h4, h5⟩ := nums H N Y
  have hsz := sz_split N (Z := Z) Y
  have hpos := sz_pos N Y
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have hL : (0 : ℚ) ≤ cL N Y := Nat.cast_nonneg _
  have hQ : (0 : ℚ) ≤ cQ N Y := Nat.cast_nonneg _
  have hqz : (0 : ℚ) ≤ qz N Z Y := Nat.cast_nonneg _
  have ms : 20 * (s : ℚ) ≤ (m - 1) * s := by nlinarith
  have md : 20 * (d : ℚ) ≤ (m - 1) * d := by nlinarith
  set 𝓢 := (big N).filter fun B => Y ∈ B with h𝓢
  have hr : (rr N Y : ℚ) = 𝓢.card := rfl
  have hT : ∑ B ∈ 𝓢, (tw N Z B Y : ℚ) = ((∑ B ∈ big N, tw N Z B Y : ℕ) : ℚ) := by
    rw [← tw_sum N Y]; push_cast; rfl
  set TT : ℚ := ((∑ B ∈ big N, tw N Z B Y : ℕ) : ℚ) with hTT
  have hTT0 : 0 ≤ TT := Nat.cast_nonneg _
  by_cases hz : ∃ z ∈ Z, N.π z = Y
  · -- special parts
    have e : ∀ B ∈ 𝓢, pay N Z m B Y = 6 * (m - 1) + (tw N Z B Y : ℚ) / 4 := fun B _ => by
      rw [pay, ite_eq_left hz]
    rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, hT, ← hr]
    have hzc : 1 ≤ (Fz N Z Y).card := by
      obtain ⟨z, hz, hz'⟩ := hz
      exact card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz', hz⟩⟩
    have hsz' : (s : ℚ) + d ≤ sz N Y - 2 + dl N Z Y := by
      have h6 := Fz_le H N Y
      have h7 : (sz N Y : ℚ) = s + d + (Fz N Z Y).card := by exact_mod_cast (by omega)
      rw [h7, dl]
      split_ifs with h
      · rw [h]; push_cast; linarith
      · rw [show (Fz N Z Y).card = 2 by omega]; push_cast; linarith
    have := mul_le_mul_of_nonneg_left hsz' (by linarith : (0 : ℚ) ≤ 6 * (m - 1))
    nlinarith
  have hzc : (Fz N Z Y).card = 0 := by rw [Fz_empty N hz, card_empty]
  have hdl : dl N Z Y = 0 := by rw [dl, hzc]; simp
  have hk : (sz N Y : ℚ) = s + d := by exact_mod_cast (by omega)
  rw [h5 hz, Nat.cast_zero] at h2 h4
  rw [hdl, mul_zero, add_zero]
  have hdeg := split_deg H.card3 N Y
  have hge := deg_part_ge H N hz
  have hq4 := q4 H N hz
  have hr0 : rr N Y = 0 ∨ (1 : ℚ) ≤ rr N Y := by
    rcases Nat.eq_zero_or_pos (rr N Y) with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  have hemp : rr N Y = 0 → 𝓢 = ∅ := fun h => card_eq_zero.1 h
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ 5 ≤ sz N Y) with h | h | h | h | h
  · -- one bag
    have hq : cQ N Y = 0 := by rw [h] at hq4; omega
    have he : cE N Y = 0 := sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [hq, he] at hdeg
    rw [h] at hge
    rcases hr0 with h6 | h6
    · rw [hemp h6, sum_empty, h, h6, hq]
      rw [cT_sum N h6] at hdeg
      have : ((6 * (m - 1) : ℕ) : ℚ) ≤ cL N Y := by exact_mod_cast (by omega)
      push_cast at this ⊢
      rw [hm1] at this
      linarith
    · by_cases h7 : rr N Y = 1
      · have e : ∀ B ∈ 𝓢, pay N Z m B Y = cL N Y := fun B _ => by
          rw [pay, ite_eq_right hz, ite_eq_left h, ite_eq_left h7]
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← hr, h7, h, hq]
        push_cast; linarith
      · have e : ∀ B ∈ 𝓢, pay N Z m B Y = 6 * (m - 1) * ((rr N Y - 1) / rr N Y) := fun B _ => by
          rw [pay, ite_eq_right hz, ite_eq_left h, ite_eq_right h7]
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← hr, h, hq]
        have : (rr N Y : ℚ) ≠ 0 := by linarith
        field_simp
        push_cast
        nlinarith
  · -- two bags
    have he : cE N Y = 0 := sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have hq : cQ N Y ≤ 6 := by rw [h] at hq4; omega
    have hq' : (cQ N Y : ℚ) ≤ 6 := by exact_mod_cast hq
    rcases hr0 with h6 | h6
    · rw [hemp h6, sum_empty, h, h6]
      rw [cT_sum N h6, he] at hdeg
      rw [h] at hge
      have := H.hm
      have : (cQ N Y : ℚ) ≤ cL N Y := by exact_mod_cast (by omega)
      push_cast; linarith
    · have e : ∀ B ∈ 𝓢, pay N Z m B Y = 6 * (m - 1) - (cQ N Y : ℚ) := fun B _ => by
        rw [pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_left h]
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← hr, h]
      push_cast; nlinarith
  · have e : ∀ B ∈ 𝓢, pay N Z m B Y = 6 * (m - 1) + (tw N Z B Y : ℚ) / 8 := fun B _ => by
      rw [pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, hT, ← hr]
    have hq : (cQ N Y : ℚ) ≤ 18 := by exact_mod_cast (by rw [h] at hq4; omega : cQ N Y ≤ 18)
    rw [h] at hk ⊢
    push_cast at hk ⊢
    have : (m - 1 : ℚ) * s + (m - 1) * d = (m - 1) * 3 := by rw [hk]; ring
    nlinarith
  · have e : ∀ B ∈ 𝓢, pay N Z m B Y = 6 * (m - 1) + (tw N Z B Y : ℚ) / 8 := fun B _ => by
      rw [pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, hT, ← hr]
    have hq : (cQ N Y : ℚ) ≤ 36 := by exact_mod_cast (by rw [h] at hq4; omega : cQ N Y ≤ 36)
    rw [h] at hk ⊢
    push_cast at hk ⊢
    have : (m - 1 : ℚ) * s + (m - 1) * d = (m - 1) * 4 := by rw [hk]; ring
    nlinarith
  · have e : ∀ B ∈ 𝓢, pay N Z m B Y = 6 * (m - 1) + (tw N Z B Y : ℚ) / 4 := fun B _ => by
      rw [pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, hT, ← hr]
    have h5' : (5 : ℚ) ≤ s + d := by rw [← hk]; exact_mod_cast h
    rw [hk]
    suffices hh : (cQ N Y : ℚ) + TT / 4 ≤ 6 * (m - 1) * (s + d - 2) by linarith
    rcases (by omega : sz N Y ≤ 7 ∨ 8 ≤ sz N Y) with h6 | h6
    · have hq : cQ N Y ≤ 18 * sz N Y := by
        have : sz N Y * ((sz N Y - 1) * 6) ≤ sz N Y * (6 * 6) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hq : (cQ N Y : ℚ) ≤ 18 * (s + d) := by rw [← hk]; exact_mod_cast hq
      exact num_a hm hs hd h5' (by linarith) hq
    · have h6' : (8 : ℚ) ≤ s + d := by rw [← hk]; exact_mod_cast h6
      exact num_b hm hs hd h6' (by linarith) (by linarith)

end

end Sparse
