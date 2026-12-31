import ReflDenseEven.Progression

/-! The solutions `e` of `(sᵉx)³ = 1` for an involution `x`, if `n` is one of them. For two solutions
`e, f` the elements `s^(e-f)` and `(xsx)^(e+f)` commute. For each prime power `pᵀ` that divides `e - n` or
`e + n` for all solutions `e` the powers of `p` can be collected: the product `τ` of the largest ones has
`s^τ` and `(xsx)^τ` commuting. -/

namespace ReflLow

open ReflDense (Sol conj_pow)

section
variable {G : Type*} [Group G] {s x : G}

/-- Two solutions. -/
lemma sol_pair (hx : x * x = 1) {e f : ℤ} (h : Sol s x e) (h' : Sol s x f) :
    Commute (s ^ (e - f)) ((x * s * x) ^ (e + f)) := by
  have := (h.neg hx).comm hx (e' := f) (d := e - f)
    (by rw [show -e + (e - f) = -f by ring]; exact h'.neg hx) h'
    (by rw [add_sub_cancel]; exact h)
  rw [show f - -e = e + f by ring] at this
  exact this.symm

lemma sol_pair' (hx : x * x = 1) {e f : ℤ} (h : Sol s x e) (h' : Sol s x f) :
    Commute (s ^ (e + f)) ((x * s * x) ^ (e - f)) := by
  have := sol_pair hx h (h'.neg hx)
  rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this

/-- If `sᵉ` commutes with `(xsx)ᵗ`, then `sᵗ = 1`. -/
lemma one_of_commute (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
    {e t : ℤ} (h : Sol s x e) (c : Commute (s ^ e) ((x * s * x) ^ t)) : s ^ t = 1 := by
  have h3 := h.cube hx
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have eU := conj_pow (s := s) hx t
  set U := (x * s * x) ^ t with hU
  set S := s ^ t with hS
  set P := s ^ e * x with hP
  have iP : P⁻¹ = x * (s ^ e)⁻¹ := by rw [hP, mul_inv_rev, ix]
  have a1 : P * S * P⁻¹ = U := by
    rw [iP, hP]
    calc s ^ e * x * S * (x * (s ^ e)⁻¹) = s ^ e * (x * S * x) * (s ^ e)⁻¹ := by simp only [mul_assoc]
      _ = U := by rw [eU, c.eq, mul_inv_cancel_right]
  have a2 : P * U * P⁻¹ = S := by
    rw [iP, hP, ← eU]
    calc s ^ e * x * (x * S * x) * (x * (s ^ e)⁻¹) = s ^ e * (x * x) * S * (x * x) * (s ^ e)⁻¹ := by
          simp only [mul_assoc]
      _ = s ^ e * S * (s ^ e)⁻¹ := by rw [hx]; simp only [mul_one]
      _ = S := by rw [hS, ← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]
  have a3 : S = U := by
    calc S = P ^ 3 * S * (P ^ 3)⁻¹ := by rw [h3, one_mul, inv_one, mul_one]
      _ = P * (P * (P * S * P⁻¹) * P⁻¹) * P⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      _ = U := by rw [a1, a2, a1]
  exact hr t t (by rw [eU, ← a3])

/-- **An odd sum.** -/
theorem one_of_odd (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
    {e n : ℤ} (h : Sol s x e) (hn : Sol s x n) (o : Odd (e + n)) : s ^ ((e - n) * (e + n)) = 1 := by
  refine one_of_commute hx hr h ?_
  have c1 : Commute (s ^ (e - n)) ((x * s * x) ^ ((e - n) * (e + n))) := by
    rw [mul_comm, zpow_mul]; exact (sol_pair hx h hn).zpow_right _
  have c2 : Commute (s ^ (e + n)) ((x * s * x) ^ ((e - n) * (e + n))) := by
    rw [zpow_mul]; exact (sol_pair' hx h hn).zpow_right _
  obtain ⟨q, hq⟩ := o
  have := (c2.zpow_left (e - q)).mul_left (c1.zpow_left (-q))
  rw [← zpow_mul, ← zpow_mul, ← zpow_add] at this
  rwa [show (e + n) * (e - q) + (e - n) * -q = e by
    have : (e + n) * (e - q) + (e - n) * -q = (e + n) * e - (2 * e) * q := by ring
    rw [this, hq]; ring] at this

end

/-! ### Collecting prime powers -/

section
variable {m : ℕ}

/-- The part of `m` prime to `p`, times `pⁱ`. -/
def lc (m p i : ℕ) : ℕ := m / p ^ m.factorization p * p ^ i

lemma lc_dvd (m0 : m ≠ 0) {p i g : ℕ} (hp : p.Prime) (hg : g ∣ m) (h : ¬ p ^ (i + 1) ∣ g) : g ∣ lc m p i := by
  have g0 : g ≠ 0 := fun h => m0 (Nat.eq_zero_of_zero_dvd (h ▸ hg))
  have h1 : g.factorization p ≤ i := by
    by_contra hcon
    exact h ((hp.pow_dvd_iff_le_factorization g0).2 (by omega))
  rw [← Nat.ordProj_mul_ordCompl_eq_self g p, mul_comm, lc]
  exact Nat.mul_dvd_mul (Nat.ordCompl_dvd_ordCompl_of_dvd hg p) (pow_dvd_pow p h1)

lemma lc_top (p : ℕ) : lc m p (m.factorization p) = m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)

/-- A member of a subgroup of `ℤ` that contains `m`. -/
lemma mem_lc (m0 : m ≠ 0) {p i : ℕ} (hp : p.Prime) (S : AddSubgroup ℤ) (hm : (m : ℤ) ∈ S) {α : ℤ}
    (hα : α ∈ S) (h : ¬ ((p ^ (i + 1) : ℕ) : ℤ) ∣ α) : (lc m p i : ℤ) ∈ S := by
  have h1 : ¬ p ^ (i + 1) ∣ Int.gcd α m := fun h' =>
    h ((Int.natCast_dvd_natCast.2 h').trans (Int.gcd_dvd_left _ _))
  have h2 : Int.gcd α m ∣ m := by exact_mod_cast Int.gcd_dvd_right α (m : ℤ)
  obtain ⟨k, hk⟩ := lc_dvd m0 hp h2 h1
  rw [hk]
  push_cast
  rw [Int.gcd_eq_gcd_ab, add_mul, mul_assoc, mul_assoc]
  refine S.add_mem ?_ ?_
  · rw [mul_comm, ← smul_eq_mul]; exact S.zsmul_mem hα _
  · rw [mul_comm, ← smul_eq_mul]; exact S.zsmul_mem hm _

/-- The product of the prime powers `p^(T p)`. -/
def tau (m : ℕ) (T : ℕ → ℕ) : ℕ := ∏ p ∈ m.primeFactors, p ^ T p

lemma mem_tau (m0 : m ≠ 0) {T : ℕ → ℕ} (S : AddSubgroup ℤ)
    (hm : (m : ℤ) ∈ S) (h : ∀ p ∈ m.primeFactors, (lc m p (T p) : ℤ) ∈ S) : (tau m T : ℤ) ∈ S := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ, ∀ z, z ∈ S ↔ g ∣ z := by
    obtain ⟨g, hg⟩ := (inferInstance : IsAddCyclic S).exists_generator
    refine ⟨g, fun z => ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨z, hz⟩)
      exact ⟨k, by rw [mul_comm]; simpa using (congrArg Subtype.val hk).symm⟩
    · rw [hk, mul_comm, ← smul_eq_mul]; exact S.zsmul_mem g.2 _
  have gm : g.natAbs ∣ m := Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 ((hg _).1 hm))
  have g0 : g.natAbs ≠ 0 := fun h => m0 (Nat.eq_zero_of_zero_dvd (h ▸ gm))
  refine (hg _).2 (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ?_))
  rw [← Nat.prod_factorization_pow_eq_self g0, Finsupp.prod_of_support_subset _
    (show g.natAbs.factorization.support ⊆ m.primeFactors from Nat.primeFactors_mono gm m0) _ (by simp)]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have h1 : g.natAbs ∣ lc m p (T p) := Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 ((hg _).1 (h p hp)))
  have h2 : m / p ^ m.factorization p ≠ 0 := (Nat.ordCompl_pos p m0).ne'
  have h3 : lc m p (T p) ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ pp.ne_zero)
  refine ((Nat.factorization_le_iff_dvd g0 h3).2 h1 p).trans ?_
  rw [lc, Nat.factorization_mul h2 (pow_ne_zero _ pp.ne_zero), Finsupp.add_apply,
    Nat.factorization_ordCompl, pp.factorization_pow]
  simp

end

end ReflLow
