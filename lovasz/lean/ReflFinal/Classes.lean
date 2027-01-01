import ReflChain.Count

/-! The number of solutions `e` of `(sᵉx)³ = 1` modulo `m`, if `e + n ≥ T` for every solution with `e + n > 0`: the classes
modulo `τ` are counted one by one. -/

namespace ReflFinal

open ReflDense (Sol)
open ReflLow (tau exists_tau)
open ReflEv (kinds)
open Finset

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **The classes of solutions**: at most `2 ^ kinds τ` classes modulo `τ`, and `τ ∣ (e - n)(e + n)`. -/
theorem exists_mod (hx : x * x = 1) (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) :
    ∃ τ : ℕ, 0 < τ ∧ τ ∣ m ∧
      (∀ d : ℕ, τ ∣ d → Commute ((x * s * x) ^ (d : ℤ)) (s ^ (d : ℤ))) ∧
      (∀ e : ℤ, Sol s x e → (τ : ℤ) ∣ (e - n) * (e + n)) ∧
      ∀ (S : Finset ℤ), (∀ e ∈ S, Sol s x e) → (∀ e ∈ S, ∀ f ∈ S, (τ : ℤ) ∣ f - e → e = f) →
        S.card ≤ 2 ^ kinds τ := by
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
  have τ0 : 0 < τ := Nat.pos_of_dvd_of_pos τm (Nat.pos_of_ne_zero m0)
  have hcop : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → IsCoprime ((p ^ T p : ℕ) : ℤ) ((q ^ T q : ℕ) : ℤ) := fun p hp q hq hpq =>
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _ ((Nat.coprime_primes (pP p hp) (pP q hq)).2 hpq))
  have hk : P'.card ≤ kinds τ := by
    have h1 : P'.erase 2 ⊆ τ.primeFactors.erase 2 := by
      refine Finset.erase_subset_erase _ fun p hp => ?_
      have h1 := (Finset.mem_filter.1 hp).1
      exact Nat.mem_primeFactors.2 ⟨pP p h1, (dvd_pow_self p (Finset.mem_filter.1 h1).2).trans
        (by rw [eτ]; exact Finset.dvd_prod_of_mem (fun p => p ^ T p) h1), τ0.ne'⟩
    have h2 := Finset.card_le_card h1
    unfold kinds
    by_cases h3 : 2 ∈ P'
    · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h3
      have h7 := (Finset.mem_filter.1 h5).2
      have h8 : T 2 ≠ 1 := fun h => h6 (by rw [h, pow_one])
      have h9 : 4 ∣ τ := (pow_dvd_pow 2 (by omega : 2 ≤ T 2)).trans
        (by rw [eτ]; exact Finset.dvd_prod_of_mem (fun p => p ^ T p) h5)
      rw [ite_eq_left h9, ← Finset.card_erase_add_one h3]
      omega
    · rw [Finset.erase_eq_of_notMem h3] at h2
      omega
  -- two solutions in one class
  let cl : ℤ → Finset ℕ := fun e => P'.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n
  have same : ∀ e f : ℤ, Sol s x e → Sol s x f → cl e = cl f → (τ : ℤ) ∣ f - e := by
    intro e f he hf h
    rw [eτ, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => hcop p hp q hq hpq) fun p hp => ?_
    by_cases hp' : p ∈ P'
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
  refine ⟨τ, τ0, τm, com, fun e he => ?_, fun S hS hne => ?_⟩
  · rw [eτ, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => hcop p hp q hq hpq) fun p hp => ?_
    rcases t2 e he p with h | h
    · exact h.mul_right _
    · exact h.mul_left _
  · refine le_trans ?_ (Nat.pow_le_pow_right two_pos hk)
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn cl (fun e _ => mem_coe.2 (mem_powerset.2 (filter_subset _ _))) ?_
    intro e he f hf h
    exact hne e he f hf (same e f (hS e he) (hS f hf) h)

/-- **The classes of solutions**, for `m` even and even sums `e + n`; then `τ` is even. -/
theorem exists_mod_even (hx : x * x = 1) (m0 : m ≠ 0) (m2 : 2 ∣ m) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n)
    (hev : ∀ e : ℤ, Sol s x e → Even (e + n)) :
    ∃ τ : ℕ, 0 < τ ∧ 2 ∣ τ ∧ τ ∣ m ∧
      (∀ d : ℕ, τ ∣ d → Commute ((x * s * x) ^ (d : ℤ)) (s ^ (d : ℤ))) ∧
      (∀ e : ℤ, Sol s x e → (τ : ℤ) ∣ (e - n) * (e + n)) ∧
      ∀ (S : Finset ℤ), (∀ e ∈ S, Sol s x e) → (∀ e ∈ S, ∀ f ∈ S, (τ : ℤ) ∣ f - e → e = f) →
        S.card ≤ 2 ^ kinds τ := by
  obtain ⟨τ, τ0, τm, com, h1, h2⟩ := exists_mod hx m0 hs hn
  by_cases h : 2 ∣ τ
  · exact ⟨τ, τ0, h, τm, com, h1, h2⟩
  have hc : Nat.Coprime 2 τ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h
  have hz : IsCoprime (2 : ℤ) τ := by exact_mod_cast Nat.isCoprime_iff_coprime.2 hc
  have hk : kinds (2 * τ) = kinds τ := by
    unfold kinds
    have e1 : ¬ 4 ∣ 2 * τ := by omega
    have e2 : ¬ 4 ∣ τ := by omega
    rw [ite_eq_right e1, ite_eq_right e2, Nat.primeFactors_mul two_ne_zero τ0.ne', Nat.prime_two.primeFactors]
    congr 2
    ext p; simp only [mem_erase, mem_union, mem_singleton]; tauto
  refine ⟨2 * τ, by omega, dvd_mul_right _ _, hc.mul_dvd_of_dvd_of_dvd m2 τm, fun d hd =>
    com d ((dvd_mul_left _ _).trans hd), fun e he => ?_, fun S hS h3 => ?_⟩
  · push_cast
    exact hz.mul_dvd ((hev e he).two_dvd.mul_left _) (h1 e he)
  · rw [hk]
    refine h2 S hS fun e he f hf h4 => h3 e he f hf ?_
    push_cast
    refine hz.mul_dvd ?_ h4
    have := dvd_sub (hev f (hS f hf)).two_dvd (hev e (hS e he)).two_dvd
    rwa [show f + n - (e + n) = f - e by ring] at this

/-- the smallest multiple of `τ` that is at least `T + r` -/
def up (τ T r : ℕ) : ℕ := τ * ((T + r + τ - 1) / τ)

lemma le_up {τ T r : ℕ} (τ0 : 0 < τ) : T + r ≤ up τ T r := by
  unfold up
  have h1 := Nat.div_add_mod (T + r + τ - 1) τ
  have h2 := Nat.mod_lt (T + r + τ - 1) τ0
  omega

lemma up_le {τ T r d : ℕ} (τ0 : 0 < τ) (h : τ ∣ d) (hd : T + r ≤ d) : up τ T r ≤ d := by
  obtain ⟨k, rfl⟩ := h
  refine Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul τ0).2 ?_))
  have : k.succ * τ = τ * k + τ := by rw [Nat.succ_mul, mul_comm]
  omega

/-- **The count.** If `e + n ≥ T` for every solution `e` with `e + n > 0`, then the solutions lie in at most `2 ^ kinds τ`
classes, and the class with `e + n ≡ -r` has at most `m / up τ T r` elements. -/
theorem count (hx : x * x = 1) (m0 : 0 < m) (m2 : 2 ∣ m) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) {T : ℕ}
    (T0 : 0 < T) (hT : ∀ e : ℤ, Sol s x e → 0 < e + n → T ≤ e + n) (hev : ∀ e : ℤ, Sol s x e → Even (e + n))
    (F : Finset ℕ) (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) :
    ∃ (τ : ℕ) (c : ℕ) (R : Finset ℕ) (N : ℕ → ℕ), 0 < τ ∧ 2 ∣ τ ∧ c < τ ∧ R.card ≤ 2 ^ kinds τ ∧
      (∀ r ∈ R, r < τ ∧ 2 ∣ r ∧ τ ∣ r * (r + c) ∧ N r * up τ T r ≤ m) ∧ 2 ∣ c ∧ 
      F.card = ∑ r ∈ R, N r := by
  classical
  obtain ⟨τ, τ0, h2, τm, com, hprod, cnt⟩ := exists_mod_even hx m0.ne' m2 hs hn hev
  have τz : (0 : ℤ) < τ := by exact_mod_cast τ0
  let ρ : ℤ → ℕ := fun e => ((-(e + n)) % τ).toNat
  have hρ : ∀ e, (ρ e : ℤ) = (-(e + n)) % τ := fun e => Int.toNat_of_nonneg (Int.emod_nonneg _ τz.ne')
  have hρ' : ∀ e, (τ : ℤ) ∣ ρ e + (e + n) := fun e => by
    have := Int.emod_add_mul_ediv (-(e + n)) τ
    exact ⟨-(-(e + n) / τ), by rw [hρ]; linarith⟩
  have hlt : ∀ e, ρ e < τ := fun e => by
    have := Int.emod_lt_of_pos (-(e + n)) τz
    rw [← hρ] at this; exact_mod_cast this
  let c : ℕ := ((2 * n) % τ).toNat
  have hc : (c : ℤ) = (2 * n) % τ := Int.toNat_of_nonneg (Int.emod_nonneg _ τz.ne')
  have hc' : (τ : ℤ) ∣ c - 2 * n := by
    have := Int.emod_add_mul_ediv (2 * n) τ
    exact ⟨-(2 * n / τ), by rw [hc]; linarith⟩
  have per : ∀ e j : ℤ, Sol s x e → Sol s x (e + m * j) := fun e j h => by
    have h1 : s ^ (e + m * j) = s ^ e := by
      rw [zpow_add, zpow_mul, zpow_natCast, hs, one_zpow, mul_one]
    unfold ReflDense.Sol at h ⊢
    rw [zpow_neg, h1, ← zpow_neg]; exact h
  -- the differences in a class
  have gap : ∀ (e : ℤ) (d : ℕ), 0 < d → τ ∣ d → Sol s x e → Sol s x (e + d) → up τ T (ρ e) ≤ d := by
    intro e d d0 hd h1 h2
    refine up_le τ0 hd ?_
    have h3 := ReflDenseEven.sol_of_commute hx h1 h2 (com d hd)
    have dz : (0 : ℤ) < d := by exact_mod_cast d0
    have q1 := Int.emod_add_mul_ediv (e + n - 1) d
    have q2 := Int.emod_nonneg (e + n - 1) dz.ne'
    have q3 := Int.emod_lt_of_pos (e + n - 1) dz
    obtain ⟨t, ht⟩ : ∃ t, t = (e + n - 1) / d := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = (e + n - 1) % d := ⟨_, rfl⟩
    rw [← ht, ← hu] at q1
    rw [← hu] at q2 q3
    have q4 : e + d * (-t) + n = u + 1 := by rw [mul_neg]; linarith
    have h4 := hT _ (h3 (-t)) (by omega)
    rw [q4] at h4
    -- `d - (u + 1)` is `ρ` modulo `τ`
    have h5 : (τ : ℤ) ∣ d - (u + 1) - ρ e := by
      have h6 : (τ : ℤ) ∣ d := by exact_mod_cast hd
      have h7 := dvd_sub ((h6.mul_right (1 + t))) (hρ' e)
      rwa [show (d : ℤ) * (1 + t) - (ρ e + (e + n)) = d - (u + 1) - ρ e by linarith] at h7
    have h8 : (ρ e : ℤ) ≤ d - (u + 1) := by
      by_contra h9
      push Not at h9
      obtain ⟨w, hw⟩ := h5
      have h10 : (ρ e : ℤ) < τ := by exact_mod_cast hlt e
      have h11 : w < 0 := by
        by_contra h; push Not at h
        have := mul_nonneg τz.le h
        linarith
      have h12 : (τ : ℤ) * w ≤ τ * (-1) := mul_le_mul_of_nonneg_left (by omega) τz.le
      linarith
    have : (T + ρ e : ℤ) ≤ d := by linarith
    exact_mod_cast this
  refine ⟨τ, c, F.image fun e : ℕ => ρ e, fun r => (F.filter fun e : ℕ => ρ e = r).card, τ0, h2, ?_, ?_, ?_, ?_, ?_⟩
  · have := Int.emod_lt_of_pos (2 * n) τz
    rw [← hc] at this; exact_mod_cast this
  · -- one solution for each class
    have h1 : ∀ r ∈ F.image fun e : ℕ => ρ e, ∃ e ∈ F, ρ (e : ℤ) = r := fun r hr => by simpa using hr
    choose! w w1 w2 using h1
    have h2 : ((F.image fun e : ℕ => ρ e).image fun r => (w r : ℤ)).card = (F.image fun e : ℕ => ρ e).card := by
      refine card_image_of_injOn fun r hr r' hr' h => ?_
      have : w r = w r' := by exact_mod_cast h
      rw [← w2 r hr, ← w2 r' hr', this]
    rw [← h2]
    refine cnt _ (fun e he => ?_) fun e he f hf h => ?_
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 he; exact (hF _ (w1 r hr)).2
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 he
      obtain ⟨r', hr', rfl⟩ := mem_image.1 hf
      have h3 : ρ (w r) = ρ (w r') := by
        have h4 : (ρ (w r) : ℤ) = ρ (w r') := by
          rw [hρ, hρ]
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by
            rwa [show -((w r : ℤ) + n) - -((w r' : ℤ) + n) = w r' - w r by ring]))
        exact_mod_cast h4
      rw [w2 r hr, w2 r' hr'] at h3
      rw [h3]
  · intro r hr
    obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hr
    refine ⟨hlt _, ?_, ?_, ?_⟩
    · have h3 : (2 : ℤ) ∣ ρ e₁ + (e₁ + n) := (by exact_mod_cast h2 : (2 : ℤ) ∣ τ).trans (hρ' e₁)
      obtain ⟨y, hy⟩ := hev _ (hF _ he₁).2
      omega
    · have h3 := hprod _ (hF _ he₁).2
      have h4 : ((ρ e₁ * (ρ e₁ + c) : ℕ) : ℤ) = (e₁ - n) * (e₁ + n) +
          ((ρ e₁ + (e₁ + n)) * (ρ e₁ + c - (e₁ + n)) - (e₁ + n) * (c - 2 * n)) := by push_cast; ring
      have h5 : (τ : ℤ) ∣ ((ρ e₁ * (ρ e₁ + c) : ℕ) : ℤ) := by
        rw [h4]
        exact dvd_add h3 (dvd_sub ((hρ' _).mul_right _) (hc'.mul_left _))
      exact_mod_cast h5
    · set U := up τ T (ρ e₁) with hU
      change (F.filter fun e : ℕ => ρ e = ρ e₁).card * U ≤ m
      set C := F.filter fun e : ℕ => ρ e = ρ e₁ with hC
      have hCne : C.Nonempty := ⟨e₁, mem_filter.2 ⟨he₁, rfl⟩⟩
      have U0 : 0 < U := by have := le_up (T := T) (r := ρ e₁) τ0; omega
      have hmU : U ≤ m := gap e₁ m m0 τm (hF _ he₁).2 (by simpa using per _ 1 (hF _ he₁).2)
      have hd : ∀ e ∈ C, ∀ f ∈ C, τ ∣ m + f - e ∧ (e < f → τ ∣ f - e) := by
        intro e he f hf
        have h1 := (mem_filter.1 he).2
        have h2 := (mem_filter.1 hf).2
        have h3 : (τ : ℤ) ∣ (f : ℤ) - e := by
          have := dvd_sub (hρ' f) (hρ' e)
          rw [h1, h2] at this
          rwa [show (ρ e₁ : ℤ) + (f + n) - (ρ e₁ + (e + n)) = f - e by ring] at this
        have h4 := (hF e (mem_filter.1 he).1).1
        have h5 : (τ : ℤ) ∣ m := by exact_mod_cast τm
        constructor
        · have h6 := dvd_add h5 h3
          have : ((m + f - e : ℕ) : ℤ) = m + (f - e) := by omega
          rw [← this] at h6; exact_mod_cast h6
        · intro hl
          have : ((f - e : ℕ) : ℤ) = f - e := by omega
          rw [← this] at h3; exact_mod_cast h3
      have far : ∀ e ∈ C, ∀ f ∈ C, e < f → e + U ≤ f ∧ f + U ≤ m + e := by
        intro e he f hf hl
        have h1 := (hF e (mem_filter.1 he).1)
        have h2 := (hF f (mem_filter.1 hf).1)
        have h3 := gap e (f - e) (by omega) ((hd e he f hf).2 hl) h1.2 (by
          rw [Nat.cast_sub hl.le, add_sub_cancel]; exact h2.2)
        have h4 := gap f (m + e - f) (by omega) (hd f hf e he).1 h2.2 (by
          have h5 : (f : ℤ) + ((m + e - f : ℕ) : ℤ) = e + m * 1 := by omega
          rw [h5]; exact per _ 1 h1.2)
        rw [(mem_filter.1 he).2] at h3
        rw [(mem_filter.1 hf).2] at h4
        omega
      obtain ⟨e₀, e1, e2⟩ : ∃ e₀ ∈ C, ∀ e ∈ C, e₀ ≤ e := ⟨C.min' hCne, C.min'_mem _, fun e he => C.min'_le e he⟩
      have h1 : C.card ≤ (range (m / U)).card := by
        refine card_le_card_of_injOn (fun e => (e - e₀) / U) (fun e he => ?_) fun e he f hf h => ?_
        · refine mem_coe.2 (mem_range.2 (Nat.lt_of_succ_le ?_))
          rw [Nat.le_div_iff_mul_le U0]
          have h2 := Nat.div_mul_le_self (e - e₀) U
          have h3 := e2 e he
          rcases h3.eq_or_lt with h4 | h4
          · simp only [h4, Nat.sub_self, Nat.zero_div]; omega
          · have := (far e₀ e1 e he h4).2
            change ((e - e₀) / U + 1) * U ≤ m
            rw [add_mul, one_mul]; omega
        · by_contra hne
          have a1 := e2 e he
          have a2 := e2 f hf
          have b1 := Nat.div_add_mod (e - e₀) U
          have b2 := Nat.div_add_mod (f - e₀) U
          have b3 := Nat.mod_lt (e - e₀) U0
          have b4 := Nat.mod_lt (f - e₀) U0
          change (e - e₀) / U = (f - e₀) / U at h
          rw [h] at b1
          rcases lt_or_gt_of_ne hne with h5 | h5
          · have := (far e he f hf h5).1; omega
          · have := (far f hf e he h5).1; omega
      rw [card_range] at h1
      exact (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
  · have h3 : (2 : ℤ) ∣ c - 2 * n := (by exact_mod_cast h2 : (2 : ℤ) ∣ τ).trans hc'
    omega
  · exact card_eq_sum_card_image _ _

end

end ReflFinal
