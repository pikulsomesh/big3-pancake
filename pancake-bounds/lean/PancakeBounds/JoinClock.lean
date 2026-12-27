import PancakeBounds.JoinCount

/-!
# Two clocks

Towards `Batching → Joining` (Claim 10 of Qin, Sun and Wang, arXiv 2612.29200). Every free end has a tick on
the clock of the first plan and one on the clock of the second. Start times are chosen first for the second plan and
then for the first, so that in nearly every cell (a pair of ticks) the signs cancel up to `o(n)`.
-/

namespace Pancake.FT
open Finset

/-- the sign of an end -/
def sig (b : Bool) : ℚ := if b then 1 else -1

theorem abs_sig (b : Bool) : |sig b| = 1 := by cases b <;> simp [sig]

theorem two_clocks (B D : ℕ) (θ : ℚ) (hθ : 0 < θ) : ∃ j n₀ : ℕ, ∀ (N : ℕ), n₀ ≤ N → ∀ {Z : Type}
    [DecidableEq Z] (E : Finset Z) (opP kP opQ kQ : Z → ℕ) (KP KQ : ℕ → ℕ → Prop)
    (IP IQ : Finset ℕ) (sP sQ : Z → Bool) (W : ℚ),
    (∀ i j, KP i j → KP j i) → (∀ i j, KQ i j → KQ j i) →
    (∀ i, by classical exact (IP.filter (KP i)).card ≤ D) →
    (∀ i, by classical exact (IQ.filter (KQ i)).card ≤ D) →
    IP.card ≤ N → IQ.card ≤ N → (∀ z ∈ E, opP z ∈ IP) → (∀ z ∈ E, opQ z ∈ IQ) →
    (∀ i, (E.filter fun z => opP z = i).card ≤ 2 * B) → (∀ i, (E.filter fun z => opQ z = i).card ≤ 2 * B) →
    |∑ z ∈ E, sig (sP z)| ≤ W → |∑ z ∈ E, sig (sQ z)| ≤ W →
    ∃ tP tQ : ℕ → ZMod (j + 1), (B * (badOps B KP IP tP).card : ℚ) ≤ θ * N ∧
      (B * (badOps B KQ IQ tQ).card : ℚ) ≤ θ * N ∧
      ∑ c : ZMod (j + 1) × ZMod (j + 1) × Bool, |∑ z ∈ E.filter (fun z =>
        (tP (opP z) + kP z, tQ (opQ z) + kQ z, sP z == sQ z) = c), sig (sP z)| ≤ θ * N + 2 * W := by
  classical
  -- the number of ticks
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * B * (2 * B + 4 * B * D + 1) / θ : ℚ)
  set J := j + 1 with hJdef
  have hJ0 : (0 : ℚ) < J := by positivity
  have hJ1 : (1 : ℚ) ≤ J := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  set θ' : ℚ := θ / (4 * J ^ 2) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  set C : ℚ := 2 * J * J * (2 * B : ℕ) ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C / θ' ^ 2)
  refine ⟨j, n₀, ?_⟩
  intro N hN Z _ E opP kP opQ kQ KP KQ IP IQ sP sQ W hKP hKQ hDP hDQ hIP hIQ hoP hoQ hfP hfQ hWP hWQ
  have hNn : (n₀ : ℚ) ≤ N := by exact_mod_cast hN
  have hsqrt : ∀ x : ℚ, x ^ 2 ≤ 2 * N * C → |x| ≤ θ' * N := by
    intro x hx
    have h1 : 2 * C < N * θ' ^ 2 := by
      have := hn₀.trans_le hNn
      rwa [div_lt_iff₀ (by positivity)] at this
    have h2 : (0 : ℚ) ≤ N := by positivity
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  let w : Bool → Z → ℚ := fun b z => if (sP z == sQ z) = b then sig (sP z) else 0
  have hw1 : ∀ b z, |w b z| ≤ 1 := by
    intro b z; simp only [w]; split_ifs
    · rw [abs_sig]
    · simp
  have hW : ∀ b, |∑ z ∈ E, w b z| ≤ W := by
    intro b
    have h1 : ∀ z, w b z = (sig (sP z) + (if b then 1 else -1) * sig (sQ z)) / 2 := by
      intro z; simp only [w]
      cases b <;> cases sP z <;> cases sQ z <;> norm_num [sig]
    simp_rw [h1]
    rw [← sum_div, sum_add_distrib, ← mul_sum, abs_div, abs_two]
    have h2 : |(if b then (1 : ℚ) else -1) * ∑ z ∈ E, sig (sQ z)| ≤ W := by
      rw [abs_mul]; cases b <;> simpa using hWQ
    have h3 := abs_add_le (∑ z ∈ E, sig (sP z)) ((if b then (1 : ℚ) else -1) * ∑ z ∈ E, sig (sQ z))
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
  obtain ⟨tQ, hQ1, hQ2⟩ := clock (T := Bool) J B D (2 * B) KQ hKQ IQ (fun i => by convert hDQ i) E opQ
    (fun z => (kQ z : ZMod J)) w hw1 (fun i => by convert hfQ i) hoQ
  -- the clock of the first plan
  obtain ⟨tP, hP1, hP2⟩ := clock (T := ZMod J × Bool) J B D (2 * B) KP hKP IP (fun i => by convert hDP i) E opP
    (fun z => (kP z : ZMod J)) (fun t z => if tQ (opQ z) + kQ z = t.1 then w t.2 z else 0)
    (by intro t z; split_ifs; exacts [hw1 _ _, by simp]) (fun i => by convert hfP i) hoP
  refine ⟨tP, tQ, hbadb _ _ _ hIP hP2, hbadb _ _ _ hIQ hQ2, ?_⟩
  have hcell : ∀ c : ZMod J × ZMod J × Bool, |∑ z ∈ E.filter (fun z =>
      (tP (opP z) + kP z, tQ (opQ z) + kQ z, sP z == sQ z) = c), sig (sP z)| ≤ 2 * (θ' * N) + W / J ^ 2 := by
    rintro ⟨c, c', b⟩
    have a1 := hcst IQ _ _ hIQ (hQ1 b c') (by positivity) (by
      rw [hC, Fintype.card_bool]; push_cast
      have : (2 : ℚ) * J * (2 * B) ^ 2 * 1 ≤ 2 * J * (2 * B) ^ 2 * J :=
        mul_le_mul_of_nonneg_left hJ1 (by positivity)
      nlinarith)
    have a2 := hcst IP _ _ hIP (hP1 (c', b) c) (by positivity) (by
      rw [hC, Fintype.card_prod, Fintype.card_bool, ZMod.card]; push_cast
      apply le_of_eq; ring)
    set x2 := ∑ z ∈ E.filter (fun z => tP (opP z) + kP z = c),
      (if tQ (opQ z) + kQ z = c' then w b z else 0) with hx2
    set x1 := ∑ z ∈ E, (if tQ (opQ z) + kQ z = c' then w b z else 0) with hx1
    have e1 : ∑ z ∈ E.filter (fun z => tQ (opQ z) + kQ z = c'), w b z = x1 := by rw [sum_filter]
    have e2 : ∑ z ∈ E.filter (fun z => (tP (opP z) + kP z, tQ (opQ z) + kQ z, sP z == sQ z) = (c, c', b)),
        sig (sP z) = x2 := by
      rw [hx2, sum_filter, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      simp only [Prod.mk.injEq, w]
      by_cases h1 : tP (opP z) + kP z = c <;> by_cases h2 : tQ (opQ z) + kQ z = c' <;>
        by_cases h3 : (sP z == sQ z) = b <;> simp [h1, h2, h3]
    rw [e1] at a1
    rw [e2]
    have a3 := hW b
    set W' := ∑ z ∈ E, w b z
    have b1 : |x1 / J| ≤ θ' * N + W / J ^ 2 := by
      have h1 : |x1| ≤ θ' * N + W / J := by
        have h2 : |W' / J| ≤ W / J := by
          rw [abs_div, abs_of_pos hJ0]; exact div_le_div_of_nonneg_right a3 hJ0.le
        have := abs_add_le (x1 - W' / J) (W' / J)
        rw [sub_add_cancel] at this
        linarith
      rw [abs_div, abs_of_pos hJ0]
      have h2 : |x1| / J ≤ (θ' * N + W / J) / J := div_le_div_of_nonneg_right h1 hJ0.le
      have h3 : θ' * N / J ≤ θ' * N := div_le_self (by positivity) hJ1
      have h4 : (θ' * N + W / J) / J = θ' * N / J + W / J ^ 2 := by field_simp
      linarith
    have := abs_add_le (x2 - x1 / J) (x1 / J)
    rw [sub_add_cancel] at this
    linarith
  refine (sum_le_card_nsmul _ _ _ fun c _ => hcell c).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [hθ']
  have : (J : ℚ) * (J * 2) * (2 * (θ / (4 * J ^ 2) * N) + W / J ^ 2) = θ * N + 2 * W := by
    field_simp; ring
  rw [← this]

end Pancake.FT
