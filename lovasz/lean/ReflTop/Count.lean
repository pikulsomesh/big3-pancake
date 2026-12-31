import ReflLow.Count

/-! The number of solutions `e` of `(sᵉx)³ = 1` in an interval. They lie in `w` classes modulo `τ`, and two
of them in one class have a large difference, or there is a residue class with a small modulus that consists of
solutions. -/

namespace ReflTop

open ReflDense (Sol conj_pow)
open ReflLow (tau exists_tau one_of_odd)

lemma low_primes {p : ℕ} (hp : p.Prime) (h : p < 15) : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  interval_cases p <;> first | decide | exact absurd hp (by norm_num)

/-- A product of `k` primes is at least `30030 · 15ᵏ⁻⁶`. -/
lemma pow_le_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 15 ^ P.card * 30030 ≤ 15 ^ 6 * ∏ p ∈ P, p := by
  classical
  let Q : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have q1 : ∏ p ∈ Q, p = 30030 := by decide
  have q2 : Q.card = 6 := by decide
  have q3 : ∀ p ∈ Q, p ≤ 15 := by decide
  have h1 := Finset.card_sdiff_add_card_inter P Q
  have h2 := Finset.prod_inter_mul_prod_sdiff P Q (fun p => p)
  rw [mul_comm] at h2
  have h3 := Finset.card_sdiff_add_card_inter Q P
  have h4 := Finset.prod_inter_mul_prod_sdiff Q P (fun p => p)
  rw [mul_comm] at h4
  rw [Finset.inter_comm] at h3 h4
  have h5 : 15 ^ (P \ Q).card ≤ ∏ p ∈ P \ Q, p := Finset.pow_card_le_prod _ _ _ fun p hp => by
    by_contra h
    exact (Finset.mem_sdiff.1 hp).2 (low_primes (hP p (Finset.mem_sdiff.1 hp).1) (by omega))
  have h6 : ∏ p ∈ Q \ P, p ≤ 15 ^ (Q \ P).card := Finset.prod_le_pow_card _ _ _ fun p hp =>
    q3 p (Finset.mem_sdiff.1 hp).1
  rw [← q1, ← q2, ← h1, ← h2, ← h3, ← h4, pow_add, pow_add]
  calc _ = (15 ^ (P \ Q).card * ∏ p ∈ Q \ P, p) * (15 ^ (P ∩ Q).card * ∏ p ∈ P ∩ Q, p) := by ring
    _ ≤ ((∏ p ∈ P \ Q, p) * 15 ^ (Q \ P).card) * (15 ^ (P ∩ Q).card * ∏ p ∈ P ∩ Q, p) := by gcongr
    _ = _ := by ring

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **Solutions in an interval.** `w` is the number of classes modulo `τ`. -/
theorem exists_classes (hx : x * x = 1) (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) :
    ∃ τ k : ℕ, 0 < τ ∧ τ ∣ m ∧ 15 ^ k * 30030 ≤ 15 ^ 6 * τ ∧
      (∀ d : ℕ, τ ∣ d → Commute ((x * s * x) ^ (d : ℤ)) (s ^ (d : ℤ))) ∧
      ∀ (S : Finset ℤ) (A : ℤ) (l δ : ℕ), 0 < δ → (∀ e ∈ S, A ≤ e ∧ e < A + l ∧ Sol s x e) →
        (∀ (e : ℤ) (d : ℕ), 0 < d → τ ∣ d → (∀ k : ℤ, Sol s x (e + d * k)) → δ ≤ d) →
        S.card ≤ 2 ^ k * (l / δ + 1) := by
  classical
  obtain ⟨T, t1, t2, t3⟩ := exists_tau hx m0 hs hn
  set τ := tau m T with hτ
  let P := m.primeFactors.filter fun p => T p ≠ 0
  have pP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have eτ : τ = ∏ p ∈ P, p ^ T p := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun p h1 h2 => ?_).symm
    have : T p = 0 := by by_contra h; exact h2 (Finset.mem_filter.2 ⟨h1, h⟩)
    rw [this, pow_zero]
  have τm : τ ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self m0]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (t1 p)
  have com : ∀ d : ℕ, τ ∣ d → Commute ((x * s * x) ^ (d : ℤ)) (s ^ (d : ℤ)) := by
    rintro _ ⟨k, rfl⟩
    push_cast
    rw [zpow_mul, zpow_mul]; exact (t3.symm.zpow_right _).zpow_left _
  refine ⟨τ, P.card, Nat.pos_of_dvd_of_pos τm (Nat.pos_of_ne_zero m0), τm, ?_, com, ?_⟩
  · refine (pow_le_prod pP).trans (Nat.mul_le_mul_left _ ?_)
    rw [eτ]
    exact Finset.prod_le_prod fun p hp => Nat.le_self_pow (Finset.mem_filter.1 hp).2 p
  -- two solutions in one class
  let cl : ℤ → Finset ℕ := fun e => P.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n
  have same : ∀ e f : ℤ, Sol s x e → Sol s x f → cl e = cl f → (τ : ℤ) ∣ f - e := by
    intro e f he hf h
    rw [eτ, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
    · exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _
        ((Nat.coprime_primes (pP p hp) (pP q hq)).2 hpq))
    · have h1 : (((p ^ T p : ℕ) : ℤ) ∣ e - n) ↔ ((p ^ T p : ℕ) : ℤ) ∣ f - n := by
        have := Finset.ext_iff.1 h p
        simpa only [cl, Finset.mem_filter, hp, true_and] using this
      by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ e - n
      · have := dvd_sub (h1.1 h2) h2; rwa [show f - n - (e - n) = f - e by ring] at this
      · have h3 := (t2 e he p).resolve_left h2
        have h4 := (t2 f hf p).resolve_left fun h => h2 (h1.2 h)
        have := dvd_sub h4 h3; rwa [show f + n - (e + n) = f - e by ring] at this
  intro S A l δ δ0 hS hδ
  by_contra hB
  obtain ⟨e, he, f, hf, hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := P.powerset ×ˢ Finset.range (l / δ + 1)) (f := fun e : ℤ => (cl e, (e - A).toNat / δ))
    (by rw [Finset.card_product, Finset.card_powerset, Finset.card_range]; exact not_le.1 hB) (fun e he => by
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩)
      have := hS e he
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  wlog hlt : e < f generalizing e f
  · exact this f hf e he hne.symm h.symm h1.symm h2.symm (by omega)
  obtain ⟨a1, a2, a3⟩ := hS e he
  obtain ⟨b1, b2, b3⟩ := hS f hf
  have e1 := Nat.div_add_mod (e - A).toNat δ
  have e2 := Nat.div_add_mod (f - A).toNat δ
  have e3 := Nat.mod_lt (e - A).toNat δ0
  have e4 := Nat.mod_lt (f - A).toNat δ0
  rw [← h2] at e2
  have hc : ((f - e).toNat : ℤ) = f - e := Int.toNat_of_nonneg (by omega)
  have hd : τ ∣ (f - e).toNat := by
    have := same e f a3 b3 h1
    rw [← hc] at this; exact_mod_cast this
  have := hδ e (f - e).toNat (by omega) hd
    (ReflDenseEven.sol_of_commute hx a3 (by rw [hc, add_sub_cancel]; exact b3) (com _ hd))
  omega

/-- **Many solutions.** -/
theorem many (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = m)
    (hm : 18 * 10 ^ 8 ≤ m) {n : ℤ} (hn : Sol s x n) (F : Finset ℕ)
    (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) (hK : m ≤ 9000 * F.card) :
    (∀ e : ℤ, Sol s x e → Even (e + n)) ∧
      (∃ (e : ℤ) (d : ℕ), 0 < d ∧ d ≤ 1160000 ∧ ∀ k : ℤ, Sol s x (e + d * k)) ∧
      ∃ w τ : ℕ, 0 < τ ∧ w ≤ 128 ∧ (w ≤ 32 ∨ 468 * w ≤ τ) ∧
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
  have big : ∀ t, k = 6 + t → 15 ^ t * 30030 ≤ τ := fun t ht => by
    rw [ht, pow_add, mul_assoc] at hk
    exact Nat.le_of_mul_le_mul_left hk (by positivity)
  have w2 : 2 ^ k ≤ 128 := by
    by_contra hcon
    have h10 : 8 ≤ k := by
      by_contra h
      exact hcon ((Nat.pow_le_pow_right two_pos (by omega : k ≤ 7)).trans (by norm_num))
    obtain ⟨t, rfl⟩ : ∃ t, k = 6 + (2 + t) := ⟨k - 8, by omega⟩
    have h1 := big _ rfl
    have h2 : 2 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
    set w := 2 ^ (6 + (2 + t)) with hw
    have h4 : 26393 * w ≤ τ := by
      rw [hw, pow_add, pow_add]
      rw [pow_add] at h1
      omega
    have h3 := full τ τ0 fun e d d0 h _ => Nat.le_of_dvd d0 h
    obtain ⟨q, hq⟩ := τm
    rw [hq, Nat.mul_div_cancel_left _ τ0] at h3
    have q0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h] at hq; omega
    have h5 : 26393 * (w * q) ≤ τ * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h4
    have h6 : w ≤ w * q := Nat.le_mul_of_pos_right _ q0
    have h7 : 0 < w := by positivity
    rw [mul_add, mul_one] at h3
    rw [← hq] at h5
    omega
  -- a small difference
  obtain ⟨e, d, d0, dτ, d1, hd⟩ : ∃ (e : ℤ) (d : ℕ), 0 < d ∧ τ ∣ d ∧ d ≤ 1160000 ∧
      ∀ k : ℤ, Sol s x (e + d * k) := by
    by_contra hcon
    have h1 := full 1160001 (by norm_num) fun e d d0 h h' => by
      by_contra h2
      exact hcon ⟨e, d, d0, h, by omega, h'⟩
    have h2 : 2 ^ k * (m / 1160001 + 1) ≤ 128 * (m / 1160001 + 1) := Nat.mul_le_mul_right _ w2
    omega
  have c := com d dτ
  have e1 : Sol s x e := by have := hd 0; rwa [mul_zero, add_zero] at this
  have e2 : Sol s x (e + d) := by have := hd 1; rwa [mul_one] at this
  have s1 : ¬ s ^ (d : ℤ) = 1 := fun h => by
    rw [zpow_natCast] at h
    have := Nat.le_of_dvd d0 (orderOf_dvd_of_pow_eq_one h); omega
  refine ⟨fun f hf => ?_, ⟨e, d, d0, d1, hd⟩, 2 ^ k, τ, τ0, w2, ?_, cnt⟩
  · by_contra ho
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
  · by_cases h : k ≤ 5
    · exact Or.inl ((Nat.pow_le_pow_right two_pos h).trans (by norm_num))
    · obtain ⟨t, rfl⟩ : ∃ t, k = 6 + t := ⟨k - 6, by omega⟩
      have h1 := big _ rfl
      have h2 : 2 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
      right
      rw [pow_add]; omega

end

end ReflTop
