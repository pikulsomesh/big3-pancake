import ReflEv.Classes
import ReflCore.Kinds

/-! The number of solutions `e` of `(sᵉx)³ = 1` modulo `m`, against the smallest difference `g` of a progression of
solutions: at most `2 ^ kinds g * (m / g)`. -/

namespace ReflChain

open ReflDense (Sol conj_pow)
open ReflLow (tau exists_tau)
open ReflEv (kinds)

lemma kinds_mono {d m : ℕ} (h : d ∣ m) (m0 : m ≠ 0) : kinds d ≤ kinds m := by
  unfold kinds
  refine Nat.add_le_add (Finset.card_le_card (Finset.erase_subset_erase _ (Nat.primeFactors_mono h m0))) ?_
  by_cases h4 : 4 ∣ d
  · rw [ite_eq_left h4, ite_eq_left (h4.trans h)]
  · rw [ite_eq_right h4]; exact Nat.zero_le _

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **Solutions in an interval.** They lie in `2ᵏ` classes modulo `τ`, where `k` is bounded by the
primes of `τ`. -/
theorem exists_classes (hx : x * x = 1) (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) :
    ∃ τ k : ℕ, 0 < τ ∧ τ ∣ m ∧ k ≤ kinds τ ∧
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
  · have h1 : P'.erase 2 ⊆ τ.primeFactors.erase 2 := by
      refine Finset.erase_subset_erase _ fun p hp => ?_
      have h1 := (Finset.mem_filter.1 hp).1
      exact Nat.mem_primeFactors.2 ⟨pP p h1, (dvd_pow_self p (Finset.mem_filter.1 h1).2).trans
        (by rw [eτ]; exact Finset.dvd_prod_of_mem (fun p => p ^ T p) h1), (Nat.pos_of_dvd_of_pos τm (Nat.pos_of_ne_zero m0)).ne'⟩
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

/-- **The smallest difference.** There is a progression of solutions with a difference `g ∣ m`, and there are at most
`2 ^ kinds g * (m / g)` solutions modulo `m`. -/
theorem exists_gap (hx : x * x = 1) (x1 : x ≠ 1) (m0 : 0 < m) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n)
    (F : Finset ℕ) (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) :
    ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (∃ e : ℤ, ∀ k : ℤ, Sol s x (e + g * k)) ∧ F.card * g ≤ 2 ^ kinds g * m := by
  classical
  obtain ⟨τ, k, τ0, τm, hk, -, cnt⟩ := exists_classes hx m0.ne' hs hn
  have per : ∀ e j : ℤ, Sol s x e → Sol s x (e + m * j) := fun e j h => by
    have h1 : s ^ (e + m * j) = s ^ e := by
      rw [zpow_add, zpow_mul, zpow_natCast, hs, one_zpow, mul_one]
    unfold ReflDense.Sol at h ⊢
    rw [zpow_neg, h1, ← zpow_neg]; exact h
  have hex : ∃ d : ℕ, 0 < d ∧ τ ∣ d ∧ ∃ e : ℤ, ∀ k : ℤ, Sol s x (e + d * k) := ⟨m, m0, τm, n, fun k => per n k hn⟩
  obtain ⟨g0, gτ, e, he⟩ := Nat.find_spec hex
  have gmin : ∀ d : ℕ, 0 < d → τ ∣ d → (∃ e : ℤ, ∀ k : ℤ, Sol s x (e + d * k)) → Nat.find hex ≤ d :=
    fun d d0 h1 h2 => Nat.find_min' hex ⟨d0, h1, h2⟩
  set g := Nat.find hex
  have hgm : g ∣ m := by
    have h1 := gmin (Nat.gcd g m) (Nat.gcd_pos_of_pos_left _ g0) (Nat.dvd_gcd gτ τm) ⟨e, fun k => by
      rw [Nat.gcd_eq_gcd_ab, show e + ((g : ℤ) * Nat.gcdA g m + m * Nat.gcdB g m) * k =
        e + g * (Nat.gcdA g m * k) + m * (Nat.gcdB g m * k) by ring]
      exact per _ _ (he _)⟩
    have h2 := Nat.le_antisymm h1 (Nat.le_of_dvd g0 (Nat.gcd_dvd_left g m))
    rw [h2]; exact Nat.gcd_dvd_right g m
  refine ⟨g, g0, hgm, ⟨e, he⟩, ?_⟩
  have h0 : ¬ Sol s x 0 := fun h => x1 (by
    unfold ReflDense.Sol at h
    simpa [hx] using h.symm)
  have h1 := cnt (F.image Nat.cast) 1 (m - 1) g g0 (fun e he => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2⟩ := hF z hz
    have : z ≠ 0 := fun h => h0 (by rw [h] at h2; exact h2)
    exact ⟨by omega, by omega, h2⟩) fun e d d0 h h' => gmin d d0 h ⟨e, h'⟩
  rw [Finset.card_image_of_injective _ Nat.cast_injective] at h1
  obtain ⟨t, ht⟩ := hgm
  have t0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ht; omega
  have h2 : (m - 1) / g + 1 ≤ t := by
    refine Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul g0).2 ?_)
    rw [mul_comm t, ← ht]; omega
  have h3 : 2 ^ k ≤ 2 ^ kinds g := Nat.pow_le_pow_right two_pos (hk.trans (kinds_mono gτ g0.ne'))
  calc F.card * g ≤ 2 ^ kinds g * t * g := Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul h3 h2))
    _ = 2 ^ kinds g * m := by rw [ht]; ring

end

/-- `2 ^ kinds m` against `m`. -/
lemma kinds_core {m : ℕ} (hm : 0 < m) :
    kinds m ≤ 3 ∨ (kinds m = 4 ∧ 420 ≤ m) ∨ 100 * 2 ^ kinds m ≤ m := by
  have m0 : m ≠ 0 := hm.ne'
  obtain ⟨w, h⟩ : ∃ w, (m.primeFactors.erase 2).card = w := ⟨_, rfl⟩
  set P := m.primeFactors.erase 2 with hP
  have pP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have n2 : 2 ∉ P := Finset.notMem_erase _ _
  set M := ∏ p ∈ P, p with hM
  have hodd : Odd M := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, hM, Nat.prime_two.prime.dvd_finsetProd_iff]
    rintro ⟨p, hp, h⟩
    exact n2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pP p hp)).1 h ▸ hp)
  have hdvd : M ∣ m := (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)
  have hMP : M.primeFactors = P := Nat.primeFactors_prod pP
  have hk : kinds m = w + if 4 ∣ m then 1 else 0 := by rw [kinds, ← hP, h]
  have h4 : 4 ∣ m → 4 * M ≤ m := fun h => Nat.le_of_dvd hm (Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by rw [show 4 = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)) h hdvd)
  have h1 : M ≤ m := Nat.le_of_dvd hm hdvd
  rcases (by omega : w ≤ 2 ∨ w = 3 ∨ w = 4 ∨ 5 ≤ w) with hw | hw | hw | hw
  · left; rw [hk]; split_ifs <;> omega
  · by_cases hd : 4 ∣ m
    · right; left
      have h105 : 105 ≤ M := by
        by_contra hc
        have := ReflFine.three_primes hodd (by omega) (by rw [hMP, h, hw])
        omega
      have := h4 hd
      rw [ite_eq_left hd, hw] at hk
      exact ⟨hk, by omega⟩
    · left; rw [hk, ite_eq_right hd]; omega
  all_goals
    have h3 := ReflTop.pow_le_prod (P := insert 2 P) (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      exacts [Nat.prime_two, pP p hp])
    rw [Finset.card_insert_of_notMem n2, Finset.prod_insert n2, h, ← hM] at h3
  · rw [hw] at h3
    by_cases hd : 4 ∣ m
    · right; right
      have := h4 hd
      rw [ite_eq_left hd, hw] at hk
      rw [hk]; omega
    · right; left
      rw [ite_eq_right hd, hw] at hk
      exact ⟨hk, by omega⟩
  · right; right
    obtain ⟨t, rfl⟩ : ∃ t, w = 5 + t := ⟨w - 5, by omega⟩
    have h6 : 15 ^ (5 + t + 1) = 15 ^ 6 * 15 ^ t := by rw [pow_add, pow_add]; ring
    rw [h6] at h3
    have h7 : 15015 * 15 ^ t ≤ M := by omega
    have h8 : 2 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
    have h9 : 2 ^ kinds m ≤ 64 * 2 ^ t := by
      rw [show 64 * 2 ^ t = 2 ^ (6 + t) by rw [pow_add]; norm_num]
      refine Nat.pow_le_pow_right two_pos ?_
      rw [hk]; split_ifs <;> omega
    omega

end ReflChain
