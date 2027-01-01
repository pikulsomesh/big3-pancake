import ReflSharp.Classes

/-! The number of solutions `e` of `(sᵉx)³ = 1`: for odd `|s|` there are few, for even `|s|` there are few or they
lie in at most 32 classes. -/

namespace ReflSharp

open ReflDense (Sol conj_pow)
open ReflLow (one_of_odd)

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **An odd order.** There are few solutions. -/
theorem few_odd (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = m)
    (hm : 1000000 ≤ m) (ho : Odd m) {n : ℤ} (hn : Sol s x n) (F : Finset ℕ)
    (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) : 860 * F.card + 24080 ≤ m ∧
      (26 * 10 ^ 5 ≤ m ∨ 2400 * F.card + 3200 ≤ m) := by
  classical
  have m0 : m ≠ 0 := by omega
  obtain ⟨τ, k, τ0, τm, hk, com, cnt⟩ := exists_classes hx m0 (by rw [← hs, pow_orderOf_eq_one]) hn
  have h1 := cnt (F.image Nat.cast) 0 m m (by omega) (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h1, h2⟩ := hF z hz
      exact ⟨by omega, by omega, h2⟩) (fun e d d0 dτ h => by
      have e1 : Sol s x e := by have := h 0; rwa [mul_zero, add_zero] at this
      have e2 : Sol s x (e + d) := by have := h 1; rwa [mul_one] at this
      have := e1.rigid hx hr (by rw [hs]; exact ho) e2 (com d dτ)
      rw [zpow_natCast] at this
      rw [← hs]; exact Nat.le_of_dvd d0 (orderOf_dvd_of_pow_eq_one this))
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.div_self (by omega)] at h1
  have hτm := Nat.le_of_dvd (by omega) τm
  by_cases h : k ≤ 7
  · have h2 : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos h
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, k = 6 + (2 + t) := ⟨k - 8, by omega⟩
    rw [pow_add, mul_assoc] at hk
    have h2 := Nat.le_of_mul_le_mul_left hk (by positivity)
    have h3 : 2 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
    rw [pow_add, pow_add] at h1
    rw [pow_add] at h2
    omega

/-- **Many solutions.** -/
theorem many (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = m)
    (hm : 2700000 ≤ m) {n : ℤ} (hn : Sol s x n) (F : Finset ℕ)
    (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) (hK : m < 860 * F.card + 24080) :
    (∀ e : ℤ, Sol s x e → Even (e + n)) ∧
      (∃ (e : ℤ) (d : ℕ), 0 < d ∧ d ≤ 60000 ∧ ∀ k : ℤ, Sol s x (e + d * k)) ∧
      ∃ w τ : ℕ, w ≤ 32 ∧
        ∀ (S : Finset ℤ) (A : ℤ) (l δ : ℕ), 0 < δ → (∀ e ∈ S, A ≤ e ∧ e < A + l ∧ Sol s x e) →
          (∀ (e : ℤ) (d : ℕ), 0 < d → τ ∣ d → (∀ k : ℤ, Sol s x (e + d * k)) → δ ≤ d) →
          S.card ≤ w * (l / δ + 1) := by
  classical
  have m0 : m ≠ 0 := by omega
  obtain ⟨τ, k, τ0, τm, hk, com, cnt⟩ := exists_classes hx m0 (by rw [← hs, pow_orderOf_eq_one]) hn
  -- the solutions below `m`
  have full : ∀ δ : ℕ, 0 < δ → (∀ (e : ℤ) (d : ℕ), 0 < d → τ ∣ d → (∀ k : ℤ, Sol s x (e + d * k)) → δ ≤ d) →
      F.card ≤ 2 ^ k * (m / δ + 1) := fun δ δ0 h => by
    have := cnt (F.image Nat.cast) 0 m δ δ0 (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h1, h2⟩ := hF z hz
      exact ⟨by omega, by omega, h2⟩) h
    rwa [Finset.card_image_of_injective _ Nat.cast_injective] at this
  have big : ∀ t, k = 6 + t → 15 ^ t * 60060 ≤ τ := fun t ht => by
    rw [ht, pow_add, mul_assoc] at hk
    exact Nat.le_of_mul_le_mul_left hk (by positivity)
  have w2 : 2 ^ k ≤ 32 := by
    by_contra hcon
    have h10 : 6 ≤ k := by
      by_contra h
      exact hcon ((Nat.pow_le_pow_right two_pos (by omega : k ≤ 5)).trans (by norm_num))
    obtain ⟨t, rfl⟩ : ∃ t, k = 6 + t := ⟨k - 6, by omega⟩
    have h1 := big _ rfl
    have h2 : 2 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
    set w := 2 ^ (6 + t) with hw
    have h3 := full τ τ0 fun e d d0 h _ => Nat.le_of_dvd d0 h
    obtain ⟨q, hq⟩ := τm
    rw [hq, Nat.mul_div_cancel_left _ τ0] at h3
    have q0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h] at hq; omega
    have h4 : 938 * w ≤ τ := by rw [hw, pow_add]; omega
    have h5 : 938 * (w * q) ≤ τ * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h4
    rw [mul_add, mul_one] at h3
    rw [← hq] at h5
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h6 : w = 64 := by rw [hw]; norm_num
      omega
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h7 : 7000 * w ≤ τ := by
        have h8 : 2 ^ t' ≤ 15 ^ t' := Nat.pow_le_pow_left (by norm_num) _
        rw [hw, pow_add, pow_succ]
        rw [pow_succ] at h1
        omega
      have h6 : w ≤ w * q := Nat.le_mul_of_pos_right _ q0
      have h9 : 7000 * (w * q) ≤ τ * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h7
      rw [← hq] at h9
      omega
  -- a small difference
  obtain ⟨e, d, d0, dτ, d1, hd⟩ : ∃ (e : ℤ) (d : ℕ), 0 < d ∧ τ ∣ d ∧ d ≤ 60000 ∧
      ∀ k : ℤ, Sol s x (e + d * k) := by
    by_contra hcon
    have h1 := full 60001 (by norm_num) fun e d d0 h h' => by
      by_contra h2
      exact hcon ⟨e, d, d0, h, by omega, h'⟩
    have h2 : 2 ^ k * (m / 60001 + 1) ≤ 32 * (m / 60001 + 1) := Nat.mul_le_mul_right _ w2
    omega
  have c := com d dτ
  have e1 : Sol s x e := by have := hd 0; rwa [mul_zero, add_zero] at this
  have e2 : Sol s x (e + d) := by have := hd 1; rwa [mul_one] at this
  have s1 : ¬ s ^ (d : ℤ) = 1 := fun h => by
    rw [zpow_natCast] at h
    have := Nat.le_of_dvd d0 (orderOf_dvd_of_pow_eq_one h); omega
  refine ⟨fun f hf => ?_, ⟨e, d, d0, d1, hd⟩, 2 ^ k, τ, w2, cnt⟩
  by_contra ho
  rw [Int.not_even_iff_odd] at ho
  have h1 := one_of_odd hx hr hf hn ho
  -- the difference is even or odd; in both cases the order is odd
  have h2 : Odd ((f - n) * (f + n)) := by
    refine Odd.mul ?_ ho
    obtain ⟨u, hu⟩ := ho; exact ⟨u - n, by linarith⟩
  have h3 : Odd (orderOf s) := by
    have := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h4 : Odd (orderOf s : ℤ) := by
      obtain ⟨u, hu⟩ := this
      rw [hu] at h2; exact (Int.odd_mul.1 h2).1
    exact_mod_cast h4
  exact s1 (e1.rigid hx hr h3 e2 c)

end

end ReflSharp
