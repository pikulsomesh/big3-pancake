import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction

/-! Multiplicative divisor sums: the weighted divisor sum `ν`, the number `τ₂` of `n` with
`n² ∣ m`, and the reduction of a bound for a multiplicative function to prime powers. -/

namespace DenseSharp

open Finset

/-- A sum over the divisors of `N` of a function of `N` and the divisor. -/
noncomputable def divSum (F : ℕ → ℕ → ℝ) (N : ℕ) : ℝ := ∑ d ∈ N.divisors, F N d

lemma divSum_mul (F : ℕ → ℕ → ℝ) {m n : ℕ} (h : m.Coprime n)
    (hF : ∀ d₁ ∈ m.divisors, ∀ d₂ ∈ n.divisors, F (m * n) (d₁ * d₂) = F m d₁ * F n d₂) :
    divSum F (m * n) = divSum F m * divSum F n := by
  unfold divSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have mn0 : ∀ d, d ∈ (m * n).divisors → m ≠ 0 ∧ n ≠ 0 := fun d hd => by
    have := (Nat.mem_divisors.1 hd).2
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  symm
  refine Finset.sum_bij' (fun p _ => p.1 * p.2) (fun d _ => (Nat.gcd d m, Nat.gcd d n))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨a1, a2⟩ := Nat.mem_divisors.1 h1
    obtain ⟨b1, b2⟩ := Nat.mem_divisors.1 h2
    exact Nat.mem_divisors.2 ⟨mul_dvd_mul a1 b1, mul_ne_zero a2 b2⟩
  · intro d hd
    obtain ⟨m0, n0⟩ := mn0 d hd
    exact Finset.mem_product.2 ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, m0⟩,
      Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, n0⟩⟩
  · rintro ⟨d₁, d₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have a1 := Nat.dvd_of_mem_divisors h1
    have b1 := Nat.dvd_of_mem_divisors h2
    have c1 : d₂.Coprime m := (h.coprime_dvd_right b1).symm
    have c2 : d₁.Coprime n := h.coprime_dvd_left a1
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.Coprime.gcd_mul_right_cancel d₁ c1, Nat.gcd_eq_left a1]
    · rw [mul_comm, Nat.Coprime.gcd_mul_right_cancel d₂ c2, Nat.gcd_eq_left b1]
  · intro d hd
    simp only
    rw [← Nat.Coprime.gcd_mul d h, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)]
  · rintro ⟨d₁, d₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact (hF _ h1 _ h2).symm

/-- The exponent `-1/5` as a function of a natural number. -/
noncomputable def zp (d : ℕ) : ℝ := (d : ℝ) ^ (-(1 / 5 : ℝ))

lemma zp_mul (a b : ℕ) : zp (a * b) = zp a * zp b := by
  unfold zp; push_cast; exact Real.mul_rpow (by positivity) (by positivity)

lemma zp_pow (p k : ℕ) : zp (p ^ k) = zp p ^ k := by
  unfold zp
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm]

lemma zp_nonneg (d : ℕ) : 0 ≤ zp d := by unfold zp; positivity

/-- `ν(N) = Σ_{d ∣ N} φ(N/d)/(N/d) · d^(-1/5)`, that is `N^(-1) Σ_{d ∣ N} φ(N/d) d^(4/5)`. -/
noncomputable def nuF (N d : ℕ) : ℝ := (Nat.totient (N / d) : ℝ) / ((N / d : ℕ) : ℝ) * zp d

noncomputable def nu (N : ℕ) : ℝ := divSum nuF N

/-- `τ₂(N)` = number of divisors `g` of `N` with `N ∣ g²`. -/
noncomputable def t2F (N d : ℕ) : ℝ := if N ∣ d * d then 1 else 0

noncomputable def tau2 (N : ℕ) : ℝ := divSum t2F N

lemma div_mul_div {m n d₁ d₂ : ℕ} (h1 : d₁ ∣ m) (h2 : d₂ ∣ n) :
    m * n / (d₁ * d₂) = m / d₁ * (n / d₂) := (Nat.div_mul_div_comm h1 h2).symm

lemma nu_mul {m n : ℕ} (h : m.Coprime n) : nu (m * n) = nu m * nu n := by
  refine divSum_mul _ h fun d₁ hd₁ d₂ hd₂ => ?_
  have e1 := Nat.dvd_of_mem_divisors hd₁
  have e2 := Nat.dvd_of_mem_divisors hd₂
  have c : (m / d₁).Coprime (n / d₂) :=
    (h.coprime_dvd_left (Nat.div_dvd_of_dvd e1)).coprime_dvd_right (Nat.div_dvd_of_dvd e2)
  unfold nuF
  rw [div_mul_div e1 e2, Nat.totient_mul c, zp_mul]
  push_cast
  ring

lemma tau2_mul {m n : ℕ} (h : m.Coprime n) : tau2 (m * n) = tau2 m * tau2 n := by
  refine divSum_mul _ h fun d₁ hd₁ d₂ hd₂ => ?_
  have e1 := Nat.dvd_of_mem_divisors hd₁
  have e2 := Nat.dvd_of_mem_divisors hd₂
  unfold t2F
  have key : m * n ∣ d₁ * d₂ * (d₁ * d₂) ↔ m ∣ d₁ * d₁ ∧ n ∣ d₂ * d₂ := by
    constructor
    · intro hd
      have e3 : d₁ * d₂ * (d₁ * d₂) = d₁ * d₁ * (d₂ * d₂) := by ring
      have hm : m ∣ d₁ * d₁ * (d₂ * d₂) := (dvd_mul_right m n).trans (e3 ▸ hd)
      have hn : n ∣ d₂ * d₂ * (d₁ * d₁) :=
        (dvd_mul_left n m).trans (by rw [mul_comm (d₂ * d₂)]; exact e3 ▸ hd)
      have c1 : m.Coprime (d₂ * d₂) := Nat.Coprime.mul_right (h.coprime_dvd_right e2)
        (h.coprime_dvd_right e2)
      have c2 : n.Coprime (d₁ * d₁) := Nat.Coprime.mul_right (h.symm.coprime_dvd_right e1)
        (h.symm.coprime_dvd_right e1)
      exact ⟨c1.dvd_of_dvd_mul_right hm, c2.dvd_of_dvd_mul_right hn⟩
    · rintro ⟨h1, h2⟩
      rw [show d₁ * d₂ * (d₁ * d₂) = d₁ * d₁ * (d₂ * d₂) by ring]
      exact mul_dvd_mul h1 h2
  rw [if_congr key rfl rfl]
  by_cases a1 : m ∣ d₁ * d₁ <;> by_cases a2 : n ∣ d₂ * d₂ <;> simp [a1, a2]

lemma nu_one : nu 1 = 1 := by simp [nu, divSum, nuF, zp]

lemma tau2_one : tau2 1 = 1 := by simp [tau2, divSum, t2F]

lemma nu_nonneg (N : ℕ) : 0 ≤ nu N := by
  unfold nu divSum nuF
  exact Finset.sum_nonneg fun d _ => mul_nonneg (div_nonneg (by positivity) (by positivity)) (zp_nonneg d)

lemma tau2_nonneg (N : ℕ) : 0 ≤ tau2 N := by
  unfold tau2 divSum t2F
  exact Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num

/-- `ν(p^k) = z^k + (1 - 1/p) Σ_{i<k} z^i` with `z = p^(-1/5)`. -/
lemma nu_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nu (p ^ k) = zp p ^ k + (1 - 1 / (p : ℝ)) * ∑ i ∈ range k, zp p ^ i := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold nu divSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ, mul_sum]
  simp only [Function.Embedding.coeFn_mk, nuF]
  rw [Nat.pow_div le_rfl hp.pos, Nat.sub_self, pow_zero, Nat.totient_one, zp_pow]
  simp only [Nat.cast_one, div_one, one_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [Nat.pow_div hi.le hp.pos, Nat.totient_prime_pow hp (by omega), zp_pow]
  congr 1
  have e : k - i = (k - i - 1) + 1 := by omega
  rw [e, pow_succ]
  push_cast
  rw [Nat.cast_sub hp.one_le]
  field_simp
  ring

/-- `τ₂(p^k) ≤ ⌊k/2⌋ + 1`. -/
lemma tau2_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : tau2 (p ^ k) ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
  unfold tau2 divSum t2F
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_boole]
  have hs : (range (k + 1)).filter (fun i => p ^ k ∣ p ^ i * p ^ i) ⊆ Icc ((k + 1) / 2) k := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    rw [← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
    have := Finset.mem_range.1 h1
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have := Finset.card_le_card hs
  rw [Nat.card_Icc] at this
  exact_mod_cast this.trans (by omega)

/-- The function bounded in the mixed case. -/
noncomputable def HM (N : ℕ) : ℝ := tau2 N ^ 4 * nu N ^ 5 * (N : ℝ) ^ (-(3 / 5 : ℝ))

/-- The function bounded in the pure case. -/
noncomputable def HP (N : ℕ) : ℝ := nu N ^ 5 * (N : ℝ) ^ (-(2 / 5 : ℝ))

lemma HM_mul {m n : ℕ} (h : m.Coprime n) : HM (m * n) = HM m * HM n := by
  unfold HM
  rw [nu_mul h, tau2_mul h]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma HP_mul {m n : ℕ} (h : m.Coprime n) : HP (m * n) = HP m * HP n := by
  unfold HP
  rw [nu_mul h]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma rpow_prime_pow (p k j : ℕ) (r : ℝ) (hr : r = -((j : ℝ) / 5)) :
    ((p ^ k : ℕ) : ℝ) ^ r = zp p ^ (j * k) := by
  unfold zp
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), hr]
  congr 1
  push_cast
  ring

/-- The value of `HM` at a prime power, bounded by a function of `z = p^(-1/5)`. -/
noncomputable def hloc (kt j : ℕ) (z q : ℝ) (k : ℕ) : ℝ :=
  ((k / 2 + 1 : ℕ) : ℝ) ^ kt * (z ^ k + q * ∑ i ∈ range k, z ^ i) ^ 5 * z ^ (j * k)

lemma HM_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HM (p ^ k) ≤ hloc 4 3 (zp p) (1 - 1 / (p : ℝ)) k := by
  unfold HM hloc
  rw [rpow_prime_pow p k 3 _ (by norm_num), ← nu_prime_pow hp]
  have := tau2_prime_pow hp k
  have h0 := tau2_nonneg (p ^ k)
  have h1 := nu_nonneg (p ^ k)
  have h2 : 0 ≤ zp p ^ (3 * k) := pow_nonneg (zp_nonneg p) _
  gcongr

lemma HP_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HP (p ^ k) = hloc 0 2 (zp p) (1 - 1 / (p : ℝ)) k := by
  unfold HP hloc
  rw [rpow_prime_pow p k 2 _ (by norm_num), ← nu_prime_pow hp]
  simp

lemma HM_nonneg (N : ℕ) : 0 ≤ HM N := by
  unfold HM; have := tau2_nonneg N; have := nu_nonneg N; positivity

lemma HP_nonneg (N : ℕ) : 0 ≤ HP N := by
  unfold HP; have := nu_nonneg N; positivity

/-- A multiplicative function bounded at odd prime powers by `c p`, with `c p = 1` outside `S`,
is bounded at odd numbers by `∏_{p ∈ S} c p`. -/
theorem mult_bound (H : ℕ → ℝ) (hmul : ∀ m n, m.Coprime n → H (m * n) = H m * H n)
    (h1 : H 1 = 1) (c : ℕ → ℝ) (hc : ∀ p, 1 ≤ c p) (S : Finset ℕ)
    (hS : ∀ p, p.Prime → p ≠ 2 → p ∉ S → c p = 1)
    (hloc : ∀ p k, p.Prime → p ≠ 2 → 1 ≤ k → 0 ≤ H (p ^ k) ∧ H (p ^ k) ≤ c p)
    {m : ℕ} (hm : Odd m) : H m ≤ ∏ p ∈ S, c p := by
  have m0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  rw [Nat.multiplicative_factorization H hmul h1 m0, Finsupp.prod, Nat.support_factorization]
  have odd : ∀ p ∈ m.primeFactors, p ≠ 2 := by
    intro p hp h2
    subst h2
    exact Nat.not_even_iff_odd.2 hm (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
  have step1 : ∏ p ∈ m.primeFactors, H (p ^ m.factorization p) ≤ ∏ p ∈ m.primeFactors, c p := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · exact (hloc p _ (Nat.prime_of_mem_primeFactors hp) (odd p hp)
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd m0
          (Nat.dvd_of_mem_primeFactors hp))).1
    · exact (hloc p _ (Nat.prime_of_mem_primeFactors hp) (odd p hp)
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd m0
          (Nat.dvd_of_mem_primeFactors hp))).2
  refine step1.trans ?_
  have c0 : ∀ p, 0 ≤ c p := fun p => zero_le_one.trans (hc p)
  have e1 : ∏ p ∈ m.primeFactors, c p = ∏ p ∈ m.primeFactors.filter (· ∈ S), c p := by
    rw [Finset.prod_filter_of_ne]
    intro p hp hne
    by_contra hc'
    exact hne (hS p (Nat.prime_of_mem_primeFactors hp) (odd p hp) hc')
  rw [e1]
  have sub : m.primeFactors.filter (· ∈ S) ⊆ S := fun p hp => (Finset.mem_filter.1 hp).2
  rw [← Finset.prod_sdiff sub]
  have : (1 : ℝ) ≤ ∏ p ∈ S \ m.primeFactors.filter (· ∈ S), c p := by
    calc (1 : ℝ) = ∏ p ∈ S \ m.primeFactors.filter (· ∈ S), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => hc p)
  have h0 : 0 ≤ ∏ p ∈ m.primeFactors.filter (· ∈ S), c p := Finset.prod_nonneg fun p _ => c0 p
  nlinarith

end DenseSharp
