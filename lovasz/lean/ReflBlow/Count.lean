import ReflEv.Classes

/-! Many solutions `e` of `(sᵉx)³ = 1`, for every order `m ≥ 2` of `s`, and an odd turn for `|K₀|` odd. -/

namespace ReflBlow

open ReflDense (Sol conj_pow)
open ReflLow (one_of_odd)
open ReflEv (kinds exists_classes)

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **Many solutions.** -/
theorem many (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = m)
    (hm : 2 ≤ m) {n : ℤ} (hn : Sol s x n) (F : Finset ℕ)
    (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) (hK : 2 * 2 ^ kinds m < F.card) :
    (∀ e : ℤ, Sol s x e → Even (e + n)) ∧
      (∃ (e : ℤ) (d : ℕ), 0 < d ∧ d < m ∧ ∀ k : ℤ, Sol s x (e + d * k)) ∧
      ∃ w τ : ℕ, w ≤ 2 ^ kinds m ∧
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
  have w2 : 2 ^ k ≤ 2 ^ kinds m := Nat.pow_le_pow_right two_pos hk
  -- a difference below `m`
  obtain ⟨e, d, d0, dτ, d1, hd⟩ : ∃ (e : ℤ) (d : ℕ), 0 < d ∧ τ ∣ d ∧ d < m ∧
      ∀ k : ℤ, Sol s x (e + d * k) := by
    by_contra hcon
    have h1 := full m (by omega) fun e d d0 h h' => by
      by_contra h2
      exact hcon ⟨e, d, d0, h, by omega, h'⟩
    rw [Nat.div_self (by omega)] at h1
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

end ReflBlow
