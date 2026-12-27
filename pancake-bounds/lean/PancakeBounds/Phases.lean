import PancakeBounds.Orders

/-!
# The arithmetic of the main count

A batch may multiply the share by `2 ^ (C (D + 2))` when it allows a new share `2 ^ (- D n)` of poor
stacks. `phases`: boundedly many blocks of `n / (4 C)` batches lose only a bounded power `2 ^ (c n)`, since the
allowed share is made smaller from block to block. `singles`: rows one by one lose at most `2 ^ (c n)`.
-/

namespace Pancake.Phases

theorem chain {p L : ℚ} (hp : 0 ≤ p) (hL : 1 ≤ L) : ∀ (s : ℕ) (y : ℕ → ℚ), (∀ k, 0 ≤ y k) →
    (∀ k < s, y k ≤ p + L * y (k + 1)) → y 0 ≤ L ^ s * (s * p + y s)
  | 0, y, _, _ => by simp
  | s + 1, y, h0, h => by
    have h1 := chain hp hL s (fun k => y (k + 1)) (fun k => h0 _) fun k hk => h (k + 1) (by omega)
    have h2 := h 0 (by omega)
    have hL0 : 0 ≤ L := by linarith
    have h3 : (1 : ℚ) ≤ L ^ (s + 1) := one_le_pow₀ hL
    calc y 0 ≤ p + L * y 1 := h2
      _ ≤ p + L * (L ^ s * (s * p + y (s + 1))) := by gcongr
      _ = p + L ^ (s + 1) * (s * p + y (s + 1)) := by rw [pow_succ]; ring
      _ ≤ L ^ (s + 1) * p + L ^ (s + 1) * (s * p + y (s + 1)) := by nlinarith
      _ = _ := by push_cast; ring

theorem phases (C : ℕ) (hC : 0 < C) (n1 : ℕ → ℕ) : ∀ i D : ℕ, ∃ D' n' : ℕ, ∀ n ≥ n', ∀ s ≤ i * (n / (4 * C)),
    ∀ y : ℕ → ℚ, (∀ k, 0 ≤ y k) →
      (∀ E, n1 E ≤ n → ∀ k < s, y k ≤ 2 ^ n / 2 ^ (E * n) + 2 ^ (C * (E + 2)) * y (k + 1)) →
      y s ≤ 1 / 2 ^ (D' * n) → y 0 ≤ 1 / 2 ^ (D * n)
  | 0, D => ⟨D, 0, fun n _ s hs y _ _ h => by
      obtain rfl : s = 0 := by simpa using hs
      exact h⟩
  | i + 1, D => by
    obtain ⟨D', n', ih⟩ := phases C hC n1 i (2 * D + 8)
    refine ⟨D', n' + n1 (2 * D + 8) + 1, fun n hn s hs y h0 h hy => ?_⟩
    set m := n / (4 * C)
    set s1 := min s m
    have h1 : y s1 ≤ 1 / 2 ^ ((2 * D + 8) * n) := by
      refine ih n (by omega) (s - s1) ?_ (fun k => y (s1 + k)) (fun _ => h0 _) (fun E hE k hk => h E hE (s1 + k) (by omega)) ?_
      · change s - s1 ≤ i * m
        rw [Nat.succ_mul] at hs; omega
      · rw [show s1 + (s - s1) = s by omega]; exact hy
    have h2 := chain (p := 2 ^ n / 2 ^ ((2 * D + 8) * n)) (L := 2 ^ (C * (2 * D + 8 + 2))) (by positivity)
      (one_le_pow₀ (by norm_num)) s1 y h0 fun k hk => h (2 * D + 8) (by omega) k (by omega)
    have h3 : 4 * (C * (2 * D + 8 + 2) * s1) ≤ (2 * D + 10) * n := by
      have h4 : m * (4 * C) ≤ n := Nat.div_mul_le_self _ _
      have h5 : s1 ≤ m := min_le_right _ _
      calc 4 * (C * (2 * D + 8 + 2) * s1) = (2 * D + 10) * (s1 * (4 * C)) := by ring
        _ ≤ (2 * D + 10) * (m * (4 * C)) := by gcongr
        _ ≤ _ := by gcongr
    have h4 : (s1 : ℚ) ≤ 2 ^ n := by
      have h5 : s1 ≤ n := (min_le_right _ _).trans (Nat.div_le_self _ _)
      exact_mod_cast h5.trans (Nat.lt_two_pow_self).le
    have h5 : (s1 : ℚ) * (2 ^ n / 2 ^ ((2 * D + 8) * n)) + y s1 ≤ 2 ^ (3 * n) / 2 ^ ((2 * D + 8) * n) := by
      have h6 : (1 : ℚ) ≤ 2 ^ (2 * n) := one_le_pow₀ (by norm_num)
      have h7 : (2 : ℚ) * 2 ^ (2 * n) ≤ 2 ^ (3 * n) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h8 : (0 : ℚ) < 2 ^ ((2 * D + 8) * n) := by positivity
      calc _ ≤ (2 : ℚ) ^ n * (2 ^ n / 2 ^ ((2 * D + 8) * n)) + 1 / 2 ^ ((2 * D + 8) * n) := by gcongr
        _ = (2 ^ (2 * n) + 1) / 2 ^ ((2 * D + 8) * n) := by
          have e : (2 : ℚ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
          rw [e]; ring
        _ ≤ _ := by gcongr; linarith
    calc y 0 ≤ _ := h2
      _ ≤ (2 ^ (C * (2 * D + 8 + 2))) ^ s1 * (2 ^ (3 * n) / 2 ^ ((2 * D + 8) * n)) := by gcongr
      _ = 2 ^ (C * (2 * D + 8 + 2) * s1 + 3 * n) / 2 ^ ((2 * D + 8) * n) := by rw [pow_add, pow_mul]; ring
      _ ≤ 1 / 2 ^ (D * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have e1 : (2 * D + 10) * n = 2 * (D * n) + 10 * n := by ring
        have e2 : (2 * D + 8) * n = 2 * (D * n) + 8 * n := by ring
        omega

theorem pow_le_fact (n v : ℕ) (hv : v ≤ n) : n ^ v ≤ 4 ^ n * v.factorial := by
  calc n ^ v ≤ (n + 1).ascFactorial v := (Nat.pow_le_pow_left (Nat.le_succ n) v).trans (Nat.pow_succ_le_ascFactorial _ _)
    _ = v.factorial * (n + v).choose v := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ v.factorial * 2 ^ (n + v) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ ≤ v.factorial * 2 ^ (2 * n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = _ := by rw [pow_mul]; norm_num [mul_comm]

theorem singles_aux (M : ℚ) (hM : 0 ≤ M) : ∀ (v : ℕ) (y : ℕ → ℚ), (∀ k < v, y k ≤ M / (v - k : ℕ) * y (k + 1)) →
    y 0 ≤ M ^ v / v.factorial * y v
  | 0, y, _ => by simp
  | v + 1, y, h => by
    have h1 := singles_aux M hM v (fun k => y (k + 1)) fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show v + 1 - (k + 1) = v - k by omega] at this
    have h2 := h 0 (by omega)
    calc y 0 ≤ M / (v + 1 : ℕ) * y 1 := h2
      _ ≤ M / (v + 1 : ℕ) * (M ^ v / v.factorial * y (v + 1)) := by gcongr
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

theorem singles (A n v : ℕ) (hv : v ≤ n) (y : ℕ → ℚ) (h0 : 0 ≤ y v)
    (h : ∀ k < v, y k ≤ A * (2 * n) / (v - k : ℕ) * y (k + 1)) : y 0 ≤ 2 ^ ((2 * A + 2) * n) * y v := by
  refine (singles_aux (A * (2 * n)) (by positivity) v y h).trans ?_
  gcongr
  rw [div_le_iff₀ (by exact_mod_cast v.factorial_pos)]
  have h1 : ((2 * A) ^ v * n ^ v : ℕ) ≤ (2 ^ (2 * A)) ^ n * (4 ^ n * v.factorial) := by
    refine Nat.mul_le_mul ?_ (pow_le_fact n v hv)
    calc (2 * A) ^ v ≤ (2 ^ (2 * A)) ^ v := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) hv
  have h2 : ((A : ℚ) * (2 * n)) ^ v = ((2 * A) ^ v * n ^ v : ℕ) := by push_cast; rw [← mul_pow]; ring
  rw [h2]
  refine le_trans (Nat.cast_le.2 h1) (le_of_eq ?_)
  push_cast
  rw [Nat.add_mul, pow_add, ← pow_mul, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]; ring

/-- the loss of a batch, as a power of two that is linear in `D` -/
theorem loss (A r a S W : ℕ) : ∃ C, 0 < C ∧ ∀ D,
    A * (4 * (2 * 2 ^ r * S * Orders.bins r (r * a) W D ^ r)) ^ a ≤ 2 ^ (C * (D + 2)) := by
  set M := A * (4 * (2 * 2 ^ r * S * (r * (r * a) ^ 2) ^ r)) ^ a
  set E := (r * a) ^ r * r * a
  refine ⟨M + 2 * r * E + W * E + 1, by omega, fun D => ?_⟩
  have h1 : A * (4 * (2 * 2 ^ r * S * Orders.bins r (r * a) W D ^ r)) ^ a = M * 2 ^ ((2 * r + (D + 2) * W) * E) := by
    have : (2 : ℕ) ^ ((2 * r + (D + 2) * W) * E) = ((2 ^ ((2 * r + (D + 2) * W) * (r * a) ^ r)) ^ r) ^ a := by
      rw [← pow_mul, ← pow_mul]; congr 1; simp only [E]; ring
    rw [this, Orders.bins, mul_pow (r * (r * a) ^ 2)]
    simp only [M]
    have e2 : ∀ P Y : ℕ, A * P ^ a * Y ^ a = A * (P * Y) ^ a := fun P Y => by rw [mul_pow, mul_assoc]
    rw [e2]; congr 2; ring
  rw [h1]
  calc M * 2 ^ ((2 * r + (D + 2) * W) * E) ≤ 2 ^ M * 2 ^ ((2 * r + (D + 2) * W) * E) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (M + (2 * r + (D + 2) * W) * E) := (pow_add _ _ _).symm
    _ ≤ _ := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have e : (M + 2 * r * E + W * E + 1) * (D + 2) = M * (D + 2) + 2 * r * E * (D + 2) + W * E * (D + 2) + (D + 2) := by ring
      have e2 : (2 * r + (D + 2) * W) * E = 2 * r * E + W * E * (D + 2) := by ring
      rw [e, e2]
      have := Nat.le_mul_of_pos_right M (show 0 < D + 2 by omega)
      have := Nat.le_mul_of_pos_right (2 * r * E) (show 0 < D + 2 by omega)
      omega

end Pancake.Phases
