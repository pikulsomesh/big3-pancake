import ReflLow.Alg

/-! If `(sᵉx)³ = 1` for at least `m/K` of the `e` below `m = |s|`, then `m` is even, and these `e` contain
all members of a residue class with a small modulus. -/

namespace ReflLow

open ReflDense (Sol conj_pow)

lemma low_primes {p : ℕ} (hp : p.Prime) (h : p < 30) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  interval_cases p <;> first | decide | exact absurd hp (by norm_num)

/-- A product of `k` primes is at least `30ᵏ/91272`. -/
lemma pow_le_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 30 ^ P.card ≤ 91272 * ∏ p ∈ P, p := by
  classical
  let Q : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}
  have q1 : ∏ p ∈ Q, p = 6469693230 := by decide
  have q2 : Q.card = 10 := by decide
  have q3 : ∀ p ∈ Q, p ≤ 30 := by decide
  have h1 := Finset.card_sdiff_add_card_inter P Q
  have h2 := Finset.prod_inter_mul_prod_sdiff P Q (fun p => p)
  rw [mul_comm] at h2
  have h3 := Finset.card_sdiff_add_card_inter Q P
  have h4 := Finset.prod_inter_mul_prod_sdiff Q P (fun p => p)
  rw [mul_comm] at h4
  rw [Finset.inter_comm] at h3 h4
  have h5 : 30 ^ (P \ Q).card ≤ ∏ p ∈ P \ Q, p := Finset.pow_card_le_prod _ _ _ fun p hp => by
    by_contra h
    exact (Finset.mem_sdiff.1 hp).2 (low_primes (hP p (Finset.mem_sdiff.1 hp).1) (by omega))
  have h6 : ∏ p ∈ Q \ P, p ≤ 30 ^ (Q \ P).card := Finset.prod_le_pow_card _ _ _ fun p hp =>
    q3 p (Finset.mem_sdiff.1 hp).1
  have h7 : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have key : 30 ^ P.card * ∏ p ∈ Q, p ≤ 30 ^ Q.card * ∏ p ∈ P, p := by
    rw [← h1, ← h2, ← h3, ← h4, pow_add, pow_add]
    calc _ = (30 ^ (P \ Q).card * ∏ p ∈ Q \ P, p) * (30 ^ (P ∩ Q).card * ∏ p ∈ P ∩ Q, p) := by ring
      _ ≤ ((∏ p ∈ P \ Q, p) * 30 ^ (Q \ P).card) * (30 ^ (P ∩ Q).card * ∏ p ∈ P ∩ Q, p) := by gcongr
      _ = _ := by ring
  rw [q1, q2] at key
  norm_num at key
  omega

section
variable {G : Type*} [Group G] {s x : G} {m : ℕ}

/-- **The exponents.** -/
theorem exists_tau (hx : x * x = 1) (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) :
    ∃ T : ℕ → ℕ, (∀ p, T p ≤ m.factorization p) ∧
      (∀ e : ℤ, Sol s x e → ∀ p, ((p ^ T p : ℕ) : ℤ) ∣ e - n ∨ ((p ^ T p : ℕ) : ℤ) ∣ e + n) ∧
      Commute (s ^ (tau m T : ℤ)) ((x * s * x) ^ (tau m T : ℤ)) := by
  classical
  let Wt : ℕ → ℕ → Prop := fun p i => ∃ e : ℤ, Sol s x e ∧ ¬ ((p ^ (i + 1) : ℕ) : ℤ) ∣ e - n ∧
    ¬ ((p ^ (i + 1) : ℕ) : ℤ) ∣ e + n
  have ex : ∀ p, ∃ i, i = m.factorization p ∨ Wt p i := fun p => ⟨_, Or.inl rfl⟩
  let T : ℕ → ℕ := fun p => Nat.find (ex p)
  have hum : (x * s * x) ^ (m : ℤ) = 1 := by rw [← conj_pow hx, zpow_natCast, hs, mul_one, hx]
  have hsm : s ^ (m : ℤ) = 1 := by rw [zpow_natCast, hs]
  let A : G → AddSubgroup ℤ := fun g =>
    { carrier := {t | Commute (s ^ t) g}
      zero_mem' := by simp
      add_mem' := fun {i j} h h' => by
        have : Commute (s ^ i * s ^ j) g := Commute.mul_left h h'
        rwa [← zpow_add] at this
      neg_mem' := fun {i} h => by
        have : Commute (s ^ i)⁻¹ g := Commute.inv_left h
        rwa [← zpow_neg] at this }
  let B : G → AddSubgroup ℤ := fun g =>
    { carrier := {t | Commute g ((x * s * x) ^ t)}
      zero_mem' := by simp
      add_mem' := fun {i j} h h' => by
        have : Commute g ((x * s * x) ^ i * (x * s * x) ^ j) := Commute.mul_right h h'
        rwa [← zpow_add] at this
      neg_mem' := fun {i} h => by
        have : Commute g ((x * s * x) ^ i)⁻¹ := Commute.inv_right h
        rwa [← zpow_neg] at this }
  have mA : ∀ g, (m : ℤ) ∈ A g := fun g => by
    change Commute (s ^ (m : ℤ)) g; rw [hsm]; exact Commute.one_left _
  have mB : ∀ g, (m : ℤ) ∈ B g := fun g => by
    change Commute g ((x * s * x) ^ (m : ℤ)); rw [hum]; exact Commute.one_right _
  have key : ∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors,
      Commute (s ^ (lc m p (T p) : ℤ)) ((x * s * x) ^ (lc m q (T q) : ℤ)) := by
    intro p hp q hq
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    have fin : ∀ α β : ℤ, Commute (s ^ α) ((x * s * x) ^ β) → ¬ ((p ^ (T p + 1) : ℕ) : ℤ) ∣ α →
        ¬ ((q ^ (T q + 1) : ℕ) : ℤ) ∣ β →
        Commute (s ^ (lc m p (T p) : ℤ)) ((x * s * x) ^ (lc m q (T q) : ℤ)) := fun α β h h1 h2 =>
      mem_lc m0 pq (B (s ^ (lc m p (T p) : ℤ))) (mB _)
        (show β ∈ B _ from mem_lc m0 pp (A ((x * s * x) ^ β)) (mA _) (show α ∈ A _ from h) h1) h2
    rcases Nat.find_spec (ex p) with h | ⟨e, he, e1, e2⟩
    · have : lc m p (T p) = m := by change lc m p (Nat.find (ex p)) = m; rw [h, lc_top]
      rw [this, hsm]; exact Commute.one_left _
    rcases Nat.find_spec (ex q) with h | ⟨f, hf, f1, f2⟩
    · have : lc m q (T q) = m := by change lc m q (Nat.find (ex q)) = m; rw [h, lc_top]
      rw [this, hum]; exact Commute.one_right _
    change ¬ ((p ^ (T p + 1) : ℕ) : ℤ) ∣ _ at e1 e2
    change ¬ ((q ^ (T q + 1) : ℕ) : ℤ) ∣ _ at f1 f2
    by_cases a1 : ((q ^ (T q + 1) : ℕ) : ℤ) ∣ e - n
    swap; · exact fin _ _ (sol_pair' hx he hn) e2 a1
    by_cases a2 : ((q ^ (T q + 1) : ℕ) : ℤ) ∣ e + n
    swap; · exact fin _ _ (sol_pair hx he hn) e1 a2
    by_cases b1 : ((p ^ (T p + 1) : ℕ) : ℤ) ∣ f - n
    swap; · exact fin _ _ (sol_pair hx hf hn) b1 f2
    by_cases b2 : ((p ^ (T p + 1) : ℕ) : ℤ) ∣ f + n
    swap; · exact fin _ _ (sol_pair' hx hf hn) b2 f1
    refine fin _ _ (sol_pair hx he hf) (fun h => e1 ?_) (fun h => f2 ?_)
    · have := dvd_add h b1; rwa [show e - f + (f - n) = e - n by ring] at this
    · have := dvd_sub h a1; rwa [show e + f - (e - n) = f + n by ring] at this
  refine ⟨T, fun p => Nat.find_min' (ex p) (Or.inl rfl), fun e he p => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (T p) with h | h
    · rw [h]; left; simp
    · have := Nat.find_min (ex p) (show T p - 1 < Nat.find (ex p) from Nat.sub_lt h one_pos)
      by_contra hcon
      push Not at hcon
      refine this (Or.inr ⟨e, he, ?_, ?_⟩) <;> rw [Nat.sub_add_cancel h]
      exacts [hcon.1, hcon.2]
  · refine mem_tau m0 (B _) (mB _) fun q hq => ?_
    exact mem_tau m0 (A _) (mA _) fun p hp => key p hp q hq

/-- **Many solutions.** -/
theorem many (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = m)
    (hm : 75 * 10 ^ 12 ≤ m) {n : ℤ} (hn : Sol s x n) (F : Finset ℕ)
    (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) (hK : m ≤ 14 * 10 ^ 5 * F.card) :
    (∀ e : ℤ, Sol s x e → Even (e + n)) ∧
      ∃ (e : ℤ) (d : ℕ), 0 < d ∧ 104000 * (d + 1) ≤ m ∧ ∀ k : ℤ, Sol s x (e + d * k) := by
  classical
  have m0 : m ≠ 0 := by omega
  obtain ⟨T, t1, t2, t3⟩ := exists_tau hx m0 (by rw [← hs, pow_orderOf_eq_one]) hn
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
  have τ0 : 0 < τ := Nat.pos_of_dvd_of_pos τm (by omega)
  have w1 : 30 ^ P.card ≤ 91272 * τ := by
    refine (pow_le_prod pP).trans (Nat.mul_le_mul_left _ ?_)
    rw [eτ]
    exact Finset.prod_le_prod fun p hp => Nat.le_self_pow (Finset.mem_filter.1 hp).2 p
  -- two solutions in one class
  let cl : ℕ → Finset ℕ := fun e => P.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n
  have same : ∀ e ∈ F, ∀ f ∈ F, cl e = cl f → (τ : ℤ) ∣ f - e := by
    intro e he f hf h
    rw [eτ, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
    · exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _
        ((Nat.coprime_primes (pP p hp) (pP q hq)).2 hpq))
    · have h1 : (((p ^ T p : ℕ) : ℤ) ∣ e - n) ↔ ((p ^ T p : ℕ) : ℤ) ∣ f - n := by
        have := Finset.ext_iff.1 h p
        simpa only [cl, Finset.mem_filter, hp, true_and] using this
      by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ e - n
      · have := dvd_sub (h1.1 h2) h2; rwa [show (f : ℤ) - n - (e - n) = f - e by ring] at this
      · have h3 := (t2 e (hF e he).2 p).resolve_left h2
        have h4 := (t2 f (hF f hf).2 p).resolve_left fun h => h2 (h1.2 h)
        have := dvd_sub h4 h3; rwa [show (f : ℤ) + n - (e + n) = f - e by ring] at this
  have coll : ∀ Bl : ℕ, 0 < Bl → 2 ^ P.card * (m / Bl + 1) < F.card →
      ∃ (e : ℤ) (d : ℕ), 0 < d ∧ d < Bl ∧ d < m ∧ τ ∣ d ∧ Sol s x e ∧ Sol s x (e + d) := by
    intro Bl B0 hB
    obtain ⟨e, he, f, hf, hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := F) (t := P.powerset ×ˢ Finset.range (m / Bl + 1)) (f := fun e : ℕ => (cl e, e / Bl))
      (by rw [Finset.card_product, Finset.card_powerset, Finset.card_range]; exact hB) (fun e he => by
        refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩)
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hF e he).1.le)))
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    wlog hlt : e < f generalizing e f
    · exact this f hf e he hne.symm h.symm h1.symm h2.symm (by omega)
    have e1 := Nat.div_add_mod e Bl
    have e2 := Nat.div_add_mod f Bl
    have e3 := Nat.mod_lt e B0
    have e4 := Nat.mod_lt f B0
    rw [← h2] at e2
    have hc : ((f - e : ℕ) : ℤ) = f - e := by push_cast [hlt.le]; ring
    refine ⟨e, f - e, by omega, by omega, by have := (hF f hf).1; omega, ?_, (hF e he).2, ?_⟩
    · have := same e he f hf h1
      rw [← hc] at this; exact_mod_cast this
    · rw [hc, add_sub_cancel]; exact (hF f hf).2
  have com : ∀ d : ℕ, τ ∣ d → Commute ((x * s * x) ^ (d : ℤ)) (s ^ (d : ℤ)) := by
    rintro _ ⟨k, rfl⟩
    push_cast
    rw [zpow_mul, zpow_mul]; exact (t3.symm.zpow_right _).zpow_left _
  -- the number of classes
  have w2 : 2 ^ P.card ≤ 512 := by
    by_contra hcon
    have h10 : 10 ≤ P.card := by
      by_contra h
      exact hcon ((Nat.pow_le_pow_right two_pos (by omega : P.card ≤ 9)).trans (by norm_num))
    set w := 2 ^ P.card with hw
    have h4 : 576650390625 * w ≤ 91272 * τ := by
      refine le_trans ?_ w1
      rw [show 30 = 15 * 2 by norm_num, mul_pow]
      exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h10))
    have h3 : F.card ≤ w * (m / τ + 1) := by
      by_contra h
      obtain ⟨_, d, d0, d1, -, d2, -⟩ := coll τ τ0 (not_le.1 h)
      exact absurd (Nat.le_of_dvd d0 d2) (not_le.2 d1)
    obtain ⟨k, hk⟩ := τm
    rw [hk, Nat.mul_div_cancel_left _ τ0] at h3
    have hm' := hm
    rw [hk] at hK hm
    have h5 : 576650390625 * (w * k) ≤ 91272 * (τ * k) := by
      calc _ = 576650390625 * w * k := by ring
        _ ≤ 91272 * τ * k := Nat.mul_le_mul_right _ h4
        _ = _ := by ring
    have h6 : τ * k ≤ 14 * 10 ^ 5 * (w * k + w) := by
      refine hK.trans (Nat.mul_le_mul_left _ (h3.trans_eq (by ring)))
    have k0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h] at hk; omega
    have h7 : τ ≤ τ * k := Nat.le_mul_of_pos_right _ k0
    omega
  -- a small difference
  obtain ⟨e, d, d0, d1, d2, d3, e1, e2⟩ := coll (m / 104000) (by omega) (by
    have h1 : m / (m / 104000) ≤ 104001 := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]; omega
    have h2 : 2 ^ P.card * (m / (m / 104000) + 1) ≤ 512 * 104002 := by gcongr; omega
    omega)
  have c := com d d3
  have s1 : ¬ s ^ (d : ℤ) = 1 := fun h => by
    rw [zpow_natCast] at h
    have := Nat.le_of_dvd d0 (orderOf_dvd_of_pow_eq_one h); omega
  refine ⟨fun f hf => ?_, e, d, d0, by omega, ReflDenseEven.sol_of_commute hx e1 e2 c⟩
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

end ReflLow
