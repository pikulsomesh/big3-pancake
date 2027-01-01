import Dense.TreeCount

/-! The account for an abstract system of triples in which two points may be on two triples, for
`m ≥ 10000`. Up to `3m/38` vertices stand for two points. -/

namespace ReflFinal.Od

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt tt_eq' one_inj)
open Classical

/-- A system of triples (lines) whose vertices (bags) stand for one or two points. A point is on
`m` lines; a vertex loses at most `n` lines for each of its points; two points have at most two
common lines; at most `e` vertices stand for two points. -/
structure SysB {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (m n e : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  hm : 10000 ≤ m
  hn : 38 * n ≤ 15 * m
  he : 38 * e ≤ 3 * m
  w12 : ∀ x, 1 ≤ w x ∧ w x ≤ 2
  exc : ∑ x, (w x - 1) ≤ e
  deg_le : ∀ x, (univ.filter fun t => x ∈ τ t).card ≤ m * w x
  deg_ge : ∀ x, m * w x ≤ (univ.filter fun t => x ∈ τ t).card + n * w x
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 2 * w x * w y
  tot : 3 * m ≤ 4 * Fintype.card V
  cut : ∀ A : Finset V, m ≤ 3 * A.card → m ≤ 3 * Aᶜ.card →
    50 * m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n e : ℕ}

/-- The numbers of a large part. -/
lemma num_large {m s W e Q : ℚ} (hm : 10000 ≤ m) (h3 : 3 ≤ s) (h1 : W ≤ 2 * s) (h2 : W ≤ s + e)
    (he : 38 * e ≤ 3 * m) (W0 : 0 ≤ W) (q1 : 2 * Q ≤ W) (q2 : Q * m ≤ W * W) :
    0 ≤ s - 2 - W / 50 - (38 / 23 - 1 / 25) * Q := by
  have hM : 0 < m := by linarith
  rcases le_total m (2 * W) with h | h
  · linarith
  have q3 : ∀ x y : ℚ, x ≤ W → W ≤ y → Q ≤ ((x + y) * W - x * y) / m := by
    intro x y h1 h2
    rw [le_div_iff₀ hM]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  rcases le_total m (5 * W) with h' | h'
  · have h3 := q3 (m / 5) (m / 2) (by linarith) (by linarith)
    have e : ((m / 5 + m / 2) * W - m / 5 * (m / 2)) / m = 7 / 10 * W - m / 10 := by field_simp; ring
    rw [e] at h3
    linarith
  rcases le_total W 6 with h6 | h6
  · have h3 := q3 0 6 W0 h6
    have : ((0 + 6) * W - 0 * 6) / m ≤ W / 1000 := by
      rw [div_le_div_iff₀ hM (by norm_num)]; nlinarith
    linarith
  · have h3 := q3 6 (m / 5) h6 (by linarith)
    have e : ((6 + m / 5) * W - 6 * (m / 5)) / m = W / 5 - 6 / 5 + 6 * (W / m) := by field_simp; ring
    have : W / m ≤ W / 10000 := div_le_div_of_nonneg_left W0 (by norm_num) hm
    rw [e] at h3
    linarith

section
variable (H : SysB τ w m n e) (N : Normal τ)

/-- the term of a part, without its blocks -/
noncomputable def gB (m : ℕ) (Y : N.P) : ℚ :=
  (sz N Y : ℚ) - 2 + 38 / 23 * ((cL N Y : ℚ) / m - (cQ N Y : ℚ) / m)

/-- What a part gives to a block. -/
structure ShB (m : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 →
    1 / 2 ≤ x ∨ 38 / 23 * (((∑ t, ct N Y t : ℕ) : ℚ) / m - (cT N B Y : ℚ) / m) ≤ x
  two : sz N Y = 2 → 8 / 9 ≤ x
  three : 3 ≤ sz N Y → 1 + ((cT N B Y : ℚ) / m) / 50 ≤ x

/-- the number of points of a part -/
noncomputable def wP (w : V → ℕ) (Y : N.P) : ℕ := ∑ x ∈ univ.filter (fun x => N.π x = Y), w x

include H

lemma m_pos : (0 : ℚ) < m := by have := H.hm; exact_mod_cast (by omega : 0 < m)

lemma wP_le (Y : N.P) : wP N w Y ≤ 2 * sz N Y := by
  rw [wP, sz, mul_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => (H.w12 x).2

lemma wP_le' (Y : N.P) : wP N w Y ≤ sz N Y + e := by
  refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ
    (univ.filter fun x => N.π x = Y))).trans H.exc) _)
  rw [sz, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

lemma q_wP (Y : N.P) : cQ N Y ≤ wP N w Y * wP N w Y := by
  have : 2 * cQ N Y ≤ 2 * (wP N w Y * wP N w Y) := by
    refine (two_q_le H.card3 N Y).trans ?_
    rw [wP, sum_mul, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, mul_sum]
    refine (sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm).trans ?_
    refine (sum_le_sum_of_subset (erase_subset _ _)).trans (le_of_eq ?_)
    exact sum_congr rfl fun y _ => by ring
  omega

lemma q_two {Y : N.P} (h : sz N Y = 2) : cQ N Y ≤ 8 := by
  have : 2 * cQ N Y ≤ sz N Y * ((sz N Y - 1) * 8) := by
    refine (two_q_le H.card3 N Y).trans ?_
    rw [sz, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← card_erase_of_mem hx, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y hy => (H.cod x y (ne_of_mem_erase hy).symm).trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (H.w12 x).2) (H.w12 y).2
  rw [h] at this
  omega

lemma degP_le (Y : N.P) : ∑ t, ct N Y t ≤ m * wP N w Y := by
  rw [← sum_deg N Y, wP, mul_sum]
  exact sum_le_sum fun x _ => H.deg_le x

lemma degP_ge (Y : N.P) : 23 * (m * wP N w Y) ≤ 38 * ∑ t, ct N Y t := by
  have h1 : m * wP N w Y ≤ ∑ t, ct N Y t + n * wP N w Y := by
    rw [← sum_deg N Y, wP, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => H.deg_ge x
  have h2 := Nat.mul_le_mul_right (wP N w Y) H.hn
  rw [mul_assoc, mul_assoc] at h2
  omega

/-- The numbers of a part. -/
lemma part_B (Y : N.P) :
    (((∑ t, ct N Y t : ℕ) : ℚ) / m = 2 * ((cQ N Y : ℚ) / m) + 3 * ((cE N Y : ℚ) / m) +
      (cL N Y : ℚ) / m + (tt N Y : ℚ) / m) ∧
    ((∑ t, ct N Y t : ℕ) : ℚ) / m ≤ wP N w Y ∧ 23 / 38 * (wP N w Y : ℚ) ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / m := by
  have hM := m_pos H
  refine ⟨?_, ?_, ?_⟩
  · rw [split_deg H.card3 N Y]
    simp only [tt]; push_cast; ring
  · rw [div_le_iff₀ hM]
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ m * wP N w Y := by exact_mod_cast degP_le H N Y
    linarith
  · rw [le_div_iff₀ hM]
    have : (23 * (m * wP N w Y) : ℚ) ≤ 38 * (∑ t, ct N Y t : ℕ) := by exact_mod_cast degP_ge H N Y
    linarith

lemma wP_ge (Y : N.P) : sz N Y ≤ wP N w Y := by
  rw [sz, wP, card_eq_sum_ones]; exact sum_le_sum fun x _ => (H.w12 x).1

/-- **Every part pays** the blocks that contain it. -/
lemma exists_share (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gB N m Y + ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B ∈ (big N).filter (fun B => Y ∈ B), ShB N m B Y (x B) := by
  obtain ⟨h1, h2, h3⟩ := part_B H N Y
  have hM := m_pos H
  have hm : (10000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hT : ((tt N Y : ℚ) / m) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), ((cT N B Y : ℚ) / m) := by
    rw [tt_eq', ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
  have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / m := by positivity
  have hE : (0 : ℚ) ≤ (cE N Y : ℚ) / m := by positivity
  have hw : (sz N Y : ℚ) ≤ wP N w Y := by exact_mod_cast wP_ge H N Y
  have hw2 : (wP N w Y : ℚ) ≤ 2 * sz N Y := by exact_mod_cast wP_le H N Y
  have hw3 : (wP N w Y : ℚ) ≤ sz N Y + e := by exact_mod_cast wP_le' H N Y
  have he8 : (38 * e : ℚ) ≤ 3 * m := by exact_mod_cast H.he
  rw [gB]
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  set Δ : ℚ := ((∑ t, ct N Y t : ℕ) : ℚ) / m
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have hc : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    simp only [h, hq, hc, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, add_zero,
      sub_zero] at h1 hw ⊢
    rcases (by omega : 𝓢.card = 0 ∨ 𝓢.card = 1 ∨ 2 ≤ 𝓢.card) with h6 | h6 | h6
    · rw [card_eq_zero] at h6
      refine ⟨fun _ => 0, ?_, fun B hB => by rw [h6] at hB; simp at hB⟩
      rw [h6, sum_empty] at hT
      rw [h6, sum_empty, card_empty]; push_cast
      linarith
    · obtain ⟨B₀, hB₀⟩ := card_eq_one.1 h6
      refine ⟨fun B => 38 / 23 * (Δ - (cT N B Y : ℚ) / m), ?_, fun B _ =>
        ⟨fun _ => Or.inr le_rfl, by omega, by omega⟩⟩
      rw [hB₀, sum_singleton] at hT ⊢
      rw [card_singleton]; push_cast
      linarith
    · refine ⟨fun _ => 1 / 2, ?_, fun B _ => ⟨fun _ => Or.inl le_rfl, by omega, by omega⟩⟩
      rw [sum_const, nsmul_eq_mul]
      have h6 : (2 : ℚ) ≤ 𝓢.card := by exact_mod_cast h6
      linarith
  · have hc : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have h4 : (cQ N Y : ℚ) / m ≤ 1 / 20 := by
      rw [div_le_iff₀ hM]
      have : (cQ N Y : ℚ) ≤ 8 := by exact_mod_cast q_two H N h
      linarith
    simp only [h, hc, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 hw ⊢
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · refine ⟨fun _ => 0, ?_, fun B hB => by rw [h6] at hB; simp at hB⟩
      rw [h6, sum_empty] at hT
      rw [h6, sum_empty, card_empty]; push_cast
      linarith
    · refine ⟨fun _ => 8 / 9, ?_, fun B _ => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
      rw [sum_const, nsmul_eq_mul]
      have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      linarith
  · refine ⟨fun B => 1 + ((cT N B Y : ℚ) / m) / 50, ?_,
      fun B _ => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    have h5 : (3 : ℚ) ≤ sz N Y := by exact_mod_cast h
    have h6 : (0 : ℚ) ≤ (tt N Y : ℚ) / m := by positivity
    have h7 := num_large (Q := (cQ N Y : ℚ) / m) hm h5 hw2 hw3 he8 (by positivity) (by linarith) (by
      rw [div_mul_cancel₀ _ hM.ne']; exact_mod_cast q_wP H N Y)
    linarith

end

end ReflFinal.Od
