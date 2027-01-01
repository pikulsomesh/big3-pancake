import ReflTop.Count

/-! The solutions `e` of `(sᵉx)³ = 1` in an interval, as in `ReflTop.Count`; the two classes modulo 2 are counted
once. -/

namespace ReflSharp

open ReflDense (Sol conj_pow)
open ReflLow (tau exists_tau)

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **Solutions in an interval.** They lie in `2ᵏ` classes modulo `τ`; the two
classes modulo 2 are equal. -/
theorem exists_classes (hx : x * x = 1) (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) :
    ∃ τ k : ℕ, 0 < τ ∧ τ ∣ m ∧ 15 ^ k * 60060 ≤ 15 ^ 6 * τ ∧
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
  let P' := P.filter fun p => p ^ T p ≠ 2
  have two : ∀ p ∈ P, p ∉ P' → p ^ T p = 2 := fun p h1 h2 => by
    by_contra h; exact h2 (Finset.mem_filter.2 ⟨h1, h⟩)
  have hP2 : ∀ p ∈ P, p ∉ P' → p = 2 := fun p h1 h2 => by
    have h3 : p ∣ 2 := by rw [← two p h1 h2]; exact dvd_pow_self p (Finset.mem_filter.1 h1).2
    exact (Nat.prime_dvd_prime_iff_eq (pP p h1) Nat.prime_two).1 h3
  refine ⟨τ, P'.card, Nat.pos_of_dvd_of_pos τm (Nat.pos_of_ne_zero m0), τm, ?_, com, ?_⟩
  · have hsub : P' ⊆ P := Finset.filter_subset _ _
    have e1 : ∏ p ∈ P', p ^ T p ≤ τ := by
      rw [eτ]; exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => Nat.one_le_pow _ _ (pP p hp).pos
    by_cases h2 : 2 ∈ P'
    · -- the power of 2 is at least 4
      have h3 := ReflTop.pow_le_prod fun p hp => pP p (hsub hp)
      have h4 : 2 * ∏ p ∈ P', p ≤ ∏ p ∈ P', p ^ T p := by
        rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ (fun p => p ^ T p) h2, ← mul_assoc]
        refine Nat.mul_le_mul ?_ (Finset.prod_le_prod fun p hp => Nat.le_self_pow
          (Finset.mem_filter.1 (hsub (Finset.mem_of_mem_erase hp))).2 p)
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h2
        have h7 := (Finset.mem_filter.1 h5).2
        have h8 : T 2 ≠ 1 := fun h => h6 (by rw [h, pow_one])
        exact Nat.pow_le_pow_right two_pos (by omega : 2 ≤ T 2)
      have h5 := Nat.mul_le_mul_left (15 ^ 6) (h4.trans e1)
      linarith
    · have h3 := ReflTop.pow_le_prod (P := insert 2 P') fun p hp => by
        rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [Nat.prime_two, pP p (hsub hp)]
      rw [Finset.card_insert_of_notMem h2, Finset.prod_insert h2, pow_succ] at h3
      have h4 : ∏ p ∈ P', p ≤ ∏ p ∈ P', p ^ T p := Finset.prod_le_prod fun p hp =>
        Nat.le_self_pow (Finset.mem_filter.1 (hsub hp)).2 p
      have h5 := Nat.mul_le_mul_left (15 ^ 6) (h4.trans e1)
      linarith
  -- two solutions in one class
  let cl : ℤ → Finset ℕ := fun e => P'.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n
  have same : ∀ e f : ℤ, Sol s x e → Sol s x f → cl e = cl f → (τ : ℤ) ∣ f - e := by
    intro e f he hf h
    rw [eτ, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
    · exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _
        ((Nat.coprime_primes (pP p hp) (pP q hq)).2 hpq))
    · by_cases hp' : p ∈ P'
      swap
      · rw [two p hp hp']
        have a1 := t2 e he p
        have a2 := t2 f hf p
        rw [two p hp hp'] at a1 a2
        push_cast at a1 a2 ⊢
        omega
      have h1 : (((p ^ T p : ℕ) : ℤ) ∣ e - n) ↔ ((p ^ T p : ℕ) : ℤ) ∣ f - n := by
        have := Finset.ext_iff.1 h p
        simpa only [cl, Finset.mem_filter (s := P'), hp', true_and] using this
      by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ e - n
      · have := dvd_sub (h1.1 h2) h2; rwa [show f - n - (e - n) = f - e by ring] at this
      · have h3 := (t2 e he p).resolve_left h2
        have h4 := (t2 f hf p).resolve_left fun h => h2 (h1.2 h)
        have := dvd_sub h4 h3; rwa [show f + n - (e + n) = f - e by ring] at this
  intro S A l δ δ0 hS hδ
  by_contra hB
  obtain ⟨e, he, f, hf, hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := P'.powerset ×ˢ Finset.range (l / δ + 1)) (f := fun e : ℤ => (cl e, (e - A).toNat / δ))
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

end

end ReflSharp
