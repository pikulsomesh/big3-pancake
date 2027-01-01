import PancakeBounds.JoinClock

/-!
# Windows, and two clocks with labels

Two counting lemmas for plans whose rows are made window by window (`JoinWindow.lean`). `windows` gives every operation a
window, so that few operations share a window with a neighbour and the signs in every window nearly cancel.
`two_clocks_lab` is `two_clocks` with a label (the window) for every free end.
-/

namespace Pancake.FT
open Finset

theorem windows (B D : ℕ) (θ : ℚ) (hθ : 0 < θ) : ∃ t n₀ : ℕ, ∀ N, n₀ ≤ N → ∀ {Z : Type} [DecidableEq Z] (E : Finset Z)
    (op : Z → ℕ) (K : ℕ → ℕ → Prop) (n : ℕ) (sg : Z → Bool), (∀ i j, K i j → K j i) →
    (∀ i, by classical exact ((range n).filter (K i)).card ≤ D) → n ≤ N → (∀ z ∈ E, op z < n) →
    (∀ i, (E.filter fun z => op z = i).card ≤ 2 * B) →
    ∃ (w : ℕ → ZMod (t + 1)) (lost : Finset ℕ), lost ⊆ range n ∧ (B * lost.card : ℚ) ≤ θ * N ∧
      (∀ i < n, i ∉ lost → ∀ j < n, j ≠ i → K i j → w i ≠ w j) ∧
      ∑ a, |∑ z ∈ E.filter (fun z => w (op z) = a), sig (sg z)| ≤ θ * N + |∑ z ∈ E, sig (sg z)| := by
  classical
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * B * (4 * D + 3) / θ : ℚ)
  set T := t + 1 with hT
  have hT0 : (0 : ℚ) < T := by positivity
  set C : ℚ := T * (2 * B : ℕ) ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C / (θ / T) ^ 2)
  refine ⟨t, n₀, ?_⟩
  intro N hN Z _ E op K n sg hK hD hn hop hf
  have hNn : (n₀ : ℚ) ≤ N := by exact_mod_cast hN
  have hnN : (n : ℚ) ≤ N := by exact_mod_cast hn
  obtain ⟨s, h1, h2⟩ := clock (T := Unit) T 1 D (2 * B) K hK (range n) (fun i => by convert hD i) E op (fun _ => 0)
    (fun _ z => sig (sg z)) (fun _ z => by rw [abs_sig]) (fun i => by convert hf i) (fun z hz => mem_range.2 (hop z hz))
  refine ⟨s, badOps 1 K (range n) s, fun i hi => (badOps_mem.1 hi).1, ?_, ?_, ?_⟩
  · rw [card_range] at h2
    push_cast at h2
    rw [div_lt_iff₀ hθ] at ht
    have htT : (t : ℚ) ≤ T := by rw [hT]; push_cast; linarith
    set x := ((badOps 1 K (range n) s).card : ℚ)
    have h3 : (B : ℚ) * x * T ≤ θ * N * T := by
      calc (B : ℚ) * x * T = B * (x * T) := by ring
        _ ≤ B * (2 * n * (2 * 1 + 4 * 1 * D + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * B * (4 * D + 3)) * n := by ring
        _ ≤ (2 * B * (4 * D + 3)) * N := mul_le_mul_of_nonneg_left hnN (by positivity)
        _ ≤ (T * θ) * N := by
          refine mul_le_mul_of_nonneg_right (ht.le.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right htT hθ.le
        _ = θ * N * T := by ring
    exact le_of_mul_le_mul_right h3 hT0
  · intro i hi hib j hj hji hKij e
    exact hib (badOps_mem.2 ⟨mem_range.2 hi, Or.inr ⟨j, mem_range.2 hj, hji, hKij, 0, Nat.one_pos, Or.inl (by simp [e])⟩⟩)
  · set tot := ∑ z ∈ E, sig (sg z)
    have h3 : ∀ a : ZMod T, |∑ z ∈ E.filter (fun z => s (op z) = a), sig (sg z)| ≤ θ / T * N + |tot| / T := by
      intro a
      have h4 := h1 () a
      rw [card_range, Fintype.card_unit] at h4
      simp only [add_zero] at h4
      set x := ∑ z ∈ E.filter (fun z => s (op z) = a), sig (sg z)
      have h5 : |x - tot / T| ≤ θ / T * N := by
        have a1 : 2 * C < N * (θ / T) ^ 2 := by
          have := hn₀.trans_le hNn
          rwa [div_lt_iff₀ (by positivity)] at this
        have a2 : (0 : ℚ) ≤ N := by positivity
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        have a3 : 2 * (n : ℚ) * ((1 : ℕ) * T * (2 * B : ℕ) ^ 2 + 1) ≤ 2 * N * C := by
          rw [hC]; push_cast
          have : (0 : ℚ) ≤ T * (2 * B) ^ 2 + 1 := by positivity
          nlinarith
        have a4 : 2 * (N : ℚ) * C ≤ (θ / T * N) ^ 2 := by nlinarith
        exact (h4.trans a3).trans a4
      have h6 := abs_add_le (x - tot / T) (tot / T)
      rw [sub_add_cancel, abs_div, abs_of_pos hT0] at h6
      linarith
    refine (sum_le_card_nsmul _ _ _ fun a _ => h3 a).trans ?_
    rw [card_univ, ZMod.card, nsmul_eq_mul]
    apply le_of_eq
    field_simp

theorem two_clocks_lab (B D t : ℕ) (θ : ℚ) (hθ : 0 < θ) : ∃ j n₀ : ℕ, ∀ (N : ℕ), n₀ ≤ N → ∀ {Z : Type}
    [DecidableEq Z] (E : Finset Z) (lab : Z → ZMod (t + 1)) (opP kP opQ kQ : Z → ℕ) (KP KQ : ℕ → ℕ → Prop)
    (IP IQ : Finset ℕ) (sP sQ : Z → Bool) (W : ZMod (t + 1) → ℚ),
    (∀ i j, KP i j → KP j i) → (∀ i j, KQ i j → KQ j i) →
    (∀ i, by classical exact (IP.filter (KP i)).card ≤ D) →
    (∀ i, by classical exact (IQ.filter (KQ i)).card ≤ D) →
    IP.card ≤ N → IQ.card ≤ N → (∀ z ∈ E, opP z ∈ IP) → (∀ z ∈ E, opQ z ∈ IQ) →
    (∀ i, (E.filter fun z => opP z = i).card ≤ 2 * B) → (∀ i, (E.filter fun z => opQ z = i).card ≤ 2 * B) →
    (∀ a, |∑ z ∈ E.filter (fun z => lab z = a), sig (sP z)| ≤ W a) →
    (∀ a, |∑ z ∈ E.filter (fun z => lab z = a), sig (sQ z)| ≤ W a) →
    ∃ tP tQ : ℕ → ZMod (j + 1), (B * (badOps B KP IP tP).card : ℚ) ≤ θ * N ∧
      (B * (badOps B KQ IQ tQ).card : ℚ) ≤ θ * N ∧
      ∑ c : ZMod (t + 1) × ZMod (j + 1) × ZMod (j + 1) × Bool, |∑ z ∈ E.filter (fun z =>
        (lab z, tP (opP z) + kP z, tQ (opQ z) + kQ z, sP z == sQ z) = c), sig (sP z)| ≤ θ * N + 2 * ∑ a, W a := by
  classical
  -- the number of ticks
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * B * (2 * B + 4 * B * D + 1) / θ : ℚ)
  set J := j + 1 with hJdef
  set T := t + 1 with hTdef
  have hJ0 : (0 : ℚ) < J := by positivity
  have hT0 : (0 : ℚ) < T := by positivity
  have hJ1 : (1 : ℚ) ≤ J := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  set θ' : ℚ := θ / (4 * T * J ^ 2) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  set C : ℚ := 2 * T * J * J * (2 * B : ℕ) ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C / θ' ^ 2)
  refine ⟨j, n₀, ?_⟩
  intro N hN Z _ E lab opP kP opQ kQ KP KQ IP IQ sP sQ W hKP hKQ hDP hDQ hIP hIQ hoP hoQ hfP hfQ hWP hWQ
  have hNn : (n₀ : ℚ) ≤ N := by exact_mod_cast hN
  have hsqrt : ∀ x : ℚ, x ^ 2 ≤ 2 * N * C → |x| ≤ θ' * N := by
    intro x hx
    have h1 : 2 * C < N * θ' ^ 2 := by
      have := hn₀.trans_le hNn
      rwa [div_lt_iff₀ (by positivity)] at this
    have h2 : (0 : ℚ) ≤ N := by positivity
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  let w : ZMod T × Bool → Z → ℚ := fun b z => if lab z = b.1 ∧ (sP z == sQ z) = b.2 then sig (sP z) else 0
  have hw1 : ∀ b z, |w b z| ≤ 1 := by
    intro b z; simp only [w]; split_ifs
    · rw [abs_sig]
    · simp
  have hW : ∀ b, |∑ z ∈ E, w b z| ≤ W b.1 := by
    rintro ⟨a, b⟩
    have h0 : ∑ z ∈ E, w (a, b) z = ∑ z ∈ E.filter (fun z => lab z = a), if (sP z == sQ z) = b then sig (sP z) else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun z _ => ?_
      simp only [w]
      by_cases h : lab z = a <;> simp [h]
    have h1 : ∀ z, (if (sP z == sQ z) = b then sig (sP z) else 0) = (sig (sP z) + (if b then 1 else -1) * sig (sQ z)) / 2 := by
      intro z
      cases b <;> cases sP z <;> cases sQ z <;> norm_num [sig]
    rw [h0]
    simp_rw [h1]
    rw [← sum_div, sum_add_distrib, ← mul_sum, abs_div, abs_two]
    have h2 : |(if b then (1 : ℚ) else -1) * ∑ z ∈ E.filter (fun z => lab z = a), sig (sQ z)| ≤ W a := by
      rw [abs_mul]; cases b <;> simpa using hWQ a
    have h3 := abs_add_le (∑ z ∈ E.filter (fun z => lab z = a), sig (sP z))
      ((if b then (1 : ℚ) else -1) * ∑ z ∈ E.filter (fun z => lab z = a), sig (sQ z))
    have h4 := hWP a
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hbadb : ∀ (K : ℕ → ℕ → Prop) (I : Finset ℕ) (s : ℕ → ZMod J), I.card ≤ N →
      ((badOps B K I s).card : ℚ) * J ≤ 2 * I.card * (2 * B + 4 * B * D + 1) →
      (B * (badOps B K I s).card : ℚ) ≤ θ * N := by
    intro K I s hI h
    have h1 : (I.card : ℚ) ≤ N := by exact_mod_cast hI
    rw [div_lt_iff₀ hθ] at hj
    have hjJ : (j : ℚ) ≤ J := by rw [hJdef]; push_cast; linarith
    have h2 : (B : ℚ) * (badOps B K I s).card * J ≤ θ * N * J := by
      calc (B : ℚ) * (badOps B K I s).card * J = B * ((badOps B K I s).card * J) := by ring
        _ ≤ B * (2 * I.card * (2 * B + 4 * B * D + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (2 * B * (2 * B + 4 * B * D + 1)) * I.card := by ring
        _ ≤ (2 * B * (2 * B + 4 * B * D + 1)) * N := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (J * θ) * N := by
          refine mul_le_mul_of_nonneg_right (hj.le.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hjJ hθ.le
        _ = θ * N * J := by ring
    exact le_of_mul_le_mul_right h2 hJ0
  have hcst : ∀ (I : Finset ℕ) (x C' : ℚ), I.card ≤ N → x ^ 2 ≤ 2 * I.card * C' → 0 ≤ C' → C' ≤ C →
      |x| ≤ θ' * N := by
    intro I x C' hI hx h0 hC'
    refine hsqrt x (hx.trans ?_)
    have h1 : (I.card : ℚ) ≤ N := by exact_mod_cast hI
    have : (I.card : ℚ) * C' ≤ N * C := mul_le_mul h1 hC' h0 (by positivity)
    linarith
  -- the clock of the second plan
  obtain ⟨tQ, hQ1, hQ2⟩ := clock (T := ZMod T × Bool) J B D (2 * B) KQ hKQ IQ (fun i => by convert hDQ i) E opQ
    (fun z => (kQ z : ZMod J)) w hw1 (fun i => by convert hfQ i) hoQ
  -- the clock of the first plan
  obtain ⟨tP, hP1, hP2⟩ := clock (T := ZMod J × (ZMod T × Bool)) J B D (2 * B) KP hKP IP (fun i => by convert hDP i) E opP
    (fun z => (kP z : ZMod J)) (fun t z => if tQ (opQ z) + kQ z = t.1 then w t.2 z else 0)
    (by intro t z; split_ifs; exacts [hw1 _ _, by simp]) (fun i => by convert hfP i) hoP
  refine ⟨tP, tQ, hbadb _ _ _ hIP hP2, hbadb _ _ _ hIQ hQ2, ?_⟩
  have hcell : ∀ c : ZMod T × ZMod J × ZMod J × Bool, |∑ z ∈ E.filter (fun z =>
      (lab z, tP (opP z) + kP z, tQ (opQ z) + kQ z, sP z == sQ z) = c), sig (sP z)| ≤ 2 * (θ' * N) + W c.1 / J ^ 2 := by
    rintro ⟨a, c, c', b⟩
    have a1 := hcst IQ _ _ hIQ (hQ1 (a, b) c') (by positivity) (by
      rw [hC, Fintype.card_prod, Fintype.card_bool, ZMod.card]; push_cast
      have : (2 : ℚ) * T * J * (2 * B) ^ 2 * 1 ≤ 2 * T * J * (2 * B) ^ 2 * J :=
        mul_le_mul_of_nonneg_left hJ1 (by positivity)
      nlinarith)
    have a2 := hcst IP _ _ hIP (hP1 (c', a, b) c) (by positivity) (by
      rw [hC, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ZMod.card, ZMod.card]; push_cast
      apply le_of_eq; ring)
    set x2 := ∑ z ∈ E.filter (fun z => tP (opP z) + kP z = c),
      (if tQ (opQ z) + kQ z = c' then w (a, b) z else 0) with hx2
    set x1 := ∑ z ∈ E, (if tQ (opQ z) + kQ z = c' then w (a, b) z else 0) with hx1
    have e1 : ∑ z ∈ E.filter (fun z => tQ (opQ z) + kQ z = c'), w (a, b) z = x1 := by rw [sum_filter]
    have e2 : ∑ z ∈ E.filter (fun z => (lab z, tP (opP z) + kP z, tQ (opQ z) + kQ z, sP z == sQ z) = (a, c, c', b)),
        sig (sP z) = x2 := by
      rw [hx2, sum_filter, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      simp only [Prod.mk.injEq, w]
      by_cases h1 : tP (opP z) + kP z = c <;> by_cases h2 : tQ (opQ z) + kQ z = c' <;>
        by_cases h3 : (sP z == sQ z) = b <;> by_cases h4 : lab z = a <;> simp [h1, h2, h3, h4]
    rw [e1] at a1
    rw [e2]
    have a3 := hW (a, b)
    set W' := ∑ z ∈ E, w (a, b) z
    have b1 : |x1 / J| ≤ θ' * N + W a / J ^ 2 := by
      have h1 : |x1| ≤ θ' * N + W a / J := by
        have h2 : |W' / J| ≤ W a / J := by
          rw [abs_div, abs_of_pos hJ0]; exact div_le_div_of_nonneg_right a3 hJ0.le
        have := abs_add_le (x1 - W' / J) (W' / J)
        rw [sub_add_cancel] at this
        linarith
      rw [abs_div, abs_of_pos hJ0]
      have h2 : |x1| / J ≤ (θ' * N + W a / J) / J := div_le_div_of_nonneg_right h1 hJ0.le
      have h3 : θ' * N / J ≤ θ' * N := div_le_self (by positivity) hJ1
      have h4 : (θ' * N + W a / J) / J = θ' * N / J + W a / J ^ 2 := by field_simp
      linarith
    have := abs_add_le (x2 - x1 / J) (x1 / J)
    rw [sub_add_cancel] at this
    linarith
  refine (sum_le_sum fun c _ => hcell c).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
    Fintype.card_bool, nsmul_eq_mul, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool, nsmul_eq_mul]
  rw [← mul_sum, ← sum_div]
  push_cast
  rw [hθ']
  have : (T : ℚ) * (J * (J * 2)) * (2 * (θ / (4 * T * J ^ 2) * N)) + J * (J * 2) * ((∑ a, W a) / J ^ 2) =
      θ * N + 2 * ∑ a, W a := by
    field_simp; ring
  have hJq : (J : ℚ) = j + 1 := by rw [hJdef]; push_cast; ring
  rw [← this]
  refine le_of_eq ?_
  rw [hJq]

end Pancake.FT
