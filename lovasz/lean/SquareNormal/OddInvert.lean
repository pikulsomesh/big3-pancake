import SquareNormal.FlatMain

/-! The easy case: `c` inverts `s = a * b`, and the order of `s` is a power of an odd prime. The words
`(c a) ^ ν` and `(c a) ^ (ν - 1) c b`, where `ν` is the order of `c * a` modulo the powers of `s`, are `s ^ v` and
`s ^ (v + 1)`. One of the two exponents is prime to the order of `s`. This case is known: the graph is a honeycomb
toroidal graph (Yang, Evans, Lai and Megson 2004). At the end, the fifth theorem of the page. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- The powers of `r` that lie in a subgroup are the powers of one of them. -/
lemma exists_least [Finite G] (N : Subgroup G) (r : G) : ∃ s : ℕ, 0 < s ∧ ∀ k : ℤ, r ^ k ∈ N ↔ (s : ℤ) ∣ k := by
  have hex : ∃ s : ℕ, 0 < s ∧ r ^ (s : ℤ) ∈ N := ⟨orderOf r, orderOf_pos _, by
    rw [zpow_natCast, pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  obtain ⟨h0, h1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h0, fun k => ⟨fun h => ?_, ?_⟩⟩
  · set s := Nat.find hex
    have hs : (0 : ℤ) < s := by exact_mod_cast h0
    have h2 : r ^ (k % s) ∈ N := by
      have e : r ^ (k % s) = r ^ k * ((r ^ (s : ℤ)) ^ (k / s))⁻¹ := by
        rw [← zpow_mul, ← zpow_neg, ← zpow_add]; congr 1
        have := Int.emod_add_mul_ediv k s; omega
      rw [e]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (Subgroup.zpow_mem _ h1 _))
    have h3 := Int.emod_nonneg k hs.ne'
    have h4 := Int.emod_lt_of_pos k hs
    refine Int.dvd_of_emod_eq_zero ?_
    by_contra h5
    refine Nat.find_min hex (m := (k % s).toNat) (by omega) ⟨by omega, ?_⟩
    rwa [Int.toNat_of_nonneg h3]
  · rintro ⟨q, rfl⟩
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h1 _

theorem ham_of_invert_odd [Fintype G] {a b c : G} (aa : a * a = 1) (bb : b * b = 1) (cc : c * c = 1)
    (a1 : a ≠ 1) (b1 : b ≠ 1) (c1 : c ≠ 1) (hab : a ≠ b) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hinv : c * (a * b) * c⁻¹ = (a * b)⁻¹) {p y : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hk : orderOf (a * b) = p ^ y) :
    Ham a b c := by
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left aa
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
  have hb : b = a * (a * b) := by rw [← mul_assoc, aa, one_mul]
  have hainv : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by rw [mul_inv_rev, ai, bi, ← mul_assoc, aa, one_mul]
  have hk3 : 3 ≤ orderOf (a * b) := by
    rcases y with _ | y
    · rw [pow_zero, orderOf_eq_one_iff] at hk
      exact absurd (by rw [eq_inv_of_mul_eq_one_left hk, bi]) hab
    · have h3 := hp.two_le
      have h4 := Nat.one_le_pow y p hp.pos
      have h5 : 3 ≤ p := by omega
      rw [hk, pow_succ]; nlinarith
  set s := a * b with hs
  have sc : ∀ e : ℤ, c * s ^ e = s ^ (-e) * c := by
    intro e
    have : c * s ^ e * c⁻¹ = s ^ (-e) := by rw [← conj_zpow, hinv, inv_zpow, zpow_neg]
    rw [← this, inv_mul_cancel_right]
  have sa : ∀ e : ℤ, a * s ^ e = s ^ (-e) * a := by
    intro e
    have : a * s ^ e * a⁻¹ = s ^ (-e) := by rw [← conj_zpow, hainv, inv_zpow, zpow_neg]
    rw [← this, inv_mul_cancel_right]
  have sR : ∀ n e : ℤ, (c * a) ^ n * s ^ e = s ^ e * (c * a) ^ n := by
    intro n e
    have h : Commute (c * a) (s ^ e) := by
      change c * a * s ^ e = s ^ e * (c * a)
      rw [mul_assoc, sa, ← mul_assoc, sc, neg_neg, mul_assoc]
    exact (h.zpow_left n).eq
  have Ra : ∀ n : ℤ, (c * a) ^ n * a = (c * a) ^ (n - 1) * c := by
    intro n
    nth_rw 1 [show n = n - 1 + 1 by ring]
    rw [zpow_add_one]; simp only [mul_assoc, aa, mul_one]
  -- every element is `s ^ e * (c a) ^ n` or `s ^ e * (c a) ^ n * c`
  have form : ∀ g : G, ∃ n e : ℤ, g = s ^ e * (c * a) ^ n ∨ g = s ^ e * (c * a) ^ n * c := by
    have keya : ∀ g : G, (∃ n e : ℤ, g = s ^ e * (c * a) ^ n ∨ g = s ^ e * (c * a) ^ n * c) →
        ∃ n e : ℤ, g * a = s ^ e * (c * a) ^ n ∨ g * a = s ^ e * (c * a) ^ n * c := by
      rintro g ⟨n, e, rfl | rfl⟩
      · exact ⟨n - 1, e, Or.inr (by rw [mul_assoc, Ra, ← mul_assoc])⟩
      · exact ⟨n + 1, e, Or.inl (by rw [zpow_add_one]; simp only [mul_assoc])⟩
    have keyc : ∀ g : G, (∃ n e : ℤ, g = s ^ e * (c * a) ^ n ∨ g = s ^ e * (c * a) ^ n * c) →
        ∃ n e : ℤ, g * c = s ^ e * (c * a) ^ n ∨ g * c = s ^ e * (c * a) ^ n * c := by
      rintro g ⟨n, e, rfl | rfl⟩
      · exact ⟨n, e, Or.inr rfl⟩
      · exact ⟨n, e, Or.inl (by rw [mul_assoc, cc, mul_one])⟩
    have keys : ∀ g : G, (∃ n e : ℤ, g = s ^ e * (c * a) ^ n ∨ g = s ^ e * (c * a) ^ n * c) →
        ∃ n e : ℤ, g * s = s ^ e * (c * a) ^ n ∨ g * s = s ^ e * (c * a) ^ n * c := by
      rintro g ⟨n, e, rfl | rfl⟩
      · refine ⟨n, e + 1, Or.inl ?_⟩
        have := sR n 1
        rw [zpow_one] at this
        rw [mul_assoc, this, ← mul_assoc, zpow_add_one]
      · refine ⟨n, e - 1, Or.inr ?_⟩
        have h1 := sR n (-1)
        have h3 := sc 1
        rw [zpow_one] at h3
        rw [mul_assoc, h3, ← mul_assoc, mul_assoc _ _ (s ^ (-1 : ℤ)), h1, ← mul_assoc, ← zpow_add, ← sub_eq_add_neg]
    have key : ∀ x ∈ ({a, b, c} : Set G), ∀ g : G, (∃ n e : ℤ, g = s ^ e * (c * a) ^ n ∨ g = s ^ e * (c * a) ^ n * c) →
        ∃ n e : ℤ, g * x = s ^ e * (c * a) ^ n ∨ g * x = s ^ e * (c * a) ^ n * c := by
      rintro x (hx | hx | hx) g hg <;> rw [hx]
      · exact keya g hg
      · rw [hb, ← mul_assoc]; exact keys _ (keya g hg)
      · exact keyc g hg
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, 0, Or.inl (by simp)⟩
    | mul_right x _ z hz ih => exact key z hz x ih
    | mul_inv_cancel x _ z hz ih =>
      have : z⁻¹ = z := by rcases hz with hz | hz | hz <;> rw [hz] <;> assumption
      rw [this]; exact key z hz x ih
  obtain ⟨ν, ν0, hν⟩ := exists_least (Subgroup.zpowers s) (c * a)
  obtain ⟨v, hv⟩ := Subgroup.mem_zpowers_iff.1 ((hν ν).2 (dvd_refl _))
  have wrap : ∀ n q e : ℤ, s ^ e * (c * a) ^ (n + ν * q) = s ^ (e + v * q) * (c * a) ^ n := by
    intro n q e
    rw [add_comm n, zpow_add, zpow_mul, ← hv, ← zpow_mul, ← mul_assoc, ← zpow_add]
  have red : ∀ n : ℤ, ∃ (n' : ℕ) (q : ℤ), n' < ν ∧ n = n' + ν * q := by
    intro n
    have h1 := Int.emod_nonneg n (show (ν : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos n (show (0 : ℤ) < ν by omega)
    have h4 := Int.emod_add_mul_ediv n ν
    exact ⟨(n % ν).toNat, n / ν, by omega, by omega⟩
  -- the number of elements
  have card : Fintype.card G = 2 * ν * orderOf s := by
    have inj : ∀ {e e' : ℕ}, e < orderOf s → e' < orderOf s → s ^ (e : ℤ) = s ^ (e' : ℤ) → e = e' := by
      intro e e' h h' he
      rw [zpow_natCast, zpow_natCast] at he
      exact pow_injOn_Iio_orderOf h h' he
    have rede : ∀ e : ℤ, ∃ e' : Fin (orderOf s), s ^ e = s ^ ((e' : ℕ) : ℤ) := by
      intro e
      have h1 := Int.emod_nonneg e (show (orderOf s : ℤ) ≠ 0 by omega)
      have h3 := Int.emod_lt_of_pos e (show (0 : ℤ) < orderOf s by omega)
      refine ⟨⟨(e % orderOf s).toNat, by omega⟩, ?_⟩
      rw [← zpow_mod_orderOf s e]; congr 1; dsimp only; omega
    have hc : ∀ n e : ℤ, c ≠ (c * a) ^ n * s ^ e := by
      intro n e h
      have h1 : (c * a) ^ n * s ^ e * s ^ (1 : ℤ) = s ^ (1 : ℤ) * ((c * a) ^ n * s ^ e) := by
        rw [mul_assoc, ← zpow_add, sR, sR, ← mul_assoc, ← zpow_add, add_comm]
      rw [← h, sc, zpow_neg, zpow_one] at h1
      have h3 : s ^ 2 = 1 := by
        have := mul_right_cancel h1
        rw [pow_two]; nth_rw 1 [← this]; exact inv_mul_cancel s
      have h4 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h3)
      omega
    have eqn : ∀ {n n' : ℕ} {e e' : ℤ}, n < ν → n' < ν → s ^ e * (c * a) ^ (n : ℤ) = s ^ e' * (c * a) ^ (n' : ℤ) →
        n = n' ∧ s ^ e = s ^ e' := by
      intro n n' e e' h1 h3 h
      have h4 : (c * a) ^ ((n : ℤ) - n') = s ^ (-e + e') := by
        rw [zpow_sub, mul_inv_eq_iff_eq_mul, zpow_add, mul_assoc, ← h, ← mul_assoc, ← zpow_add, neg_add_cancel,
          zpow_zero, one_mul]
      have h5 := (hν _).1 (h4 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers s) _)
      have h6 := Int.eq_zero_of_abs_lt_dvd h5 (abs_lt.2 ⟨by omega, by omega⟩)
      have h7 : n = n' := by omega
      subst h7; exact ⟨rfl, mul_right_cancel h⟩
    have no : ∀ n n' e e' : ℤ, s ^ e * (c * a) ^ n ≠ s ^ e' * (c * a) ^ n' * c := by
      intro n n' e e' h
      refine hc (n - n') (e - e') ?_
      have h3 : c = ((c * a) ^ n')⁻¹ * ((s ^ e')⁻¹ * (s ^ e * (c * a) ^ n)) := by
        rw [h, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]
      rw [← zpow_neg, ← zpow_neg, ← mul_assoc (s ^ (-e')), ← zpow_add, ← sR, ← mul_assoc, ← zpow_add] at h3
      rw [show n - n' = -n' + n by ring, show e - e' = -e' + e by ring]
      exact h3
    let f : (Fin ν × Fin (orderOf s)) × Bool → G := fun q =>
      if q.2 then s ^ ((q.1.2 : ℕ) : ℤ) * (c * a) ^ ((q.1.1 : ℕ) : ℤ) * c else s ^ ((q.1.2 : ℕ) : ℤ) * (c * a) ^ ((q.1.1 : ℕ) : ℤ)
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨⟨x, e⟩, u⟩ ⟨⟨x', e'⟩, u'⟩ h
        cases u <;> cases u'
        · have h' : s ^ ((e : ℕ) : ℤ) * (c * a) ^ ((x : ℕ) : ℤ) = s ^ ((e' : ℕ) : ℤ) * (c * a) ^ ((x' : ℕ) : ℤ) := h
          obtain ⟨h1, h3⟩ := eqn x.2 x'.2 h'
          rw [Fin.ext h1, Fin.ext (inj e.2 e'.2 h3)]
        · exact absurd h (no _ _ _ _)
        · exact absurd h.symm (no _ _ _ _)
        · have h' : s ^ ((e : ℕ) : ℤ) * (c * a) ^ ((x : ℕ) : ℤ) * c = s ^ ((e' : ℕ) : ℤ) * (c * a) ^ ((x' : ℕ) : ℤ) * c := h
          obtain ⟨h1, h3⟩ := eqn x.2 x'.2 (mul_right_cancel h')
          rw [Fin.ext h1, Fin.ext (inj e.2 e'.2 h3)]
      · intro g
        obtain ⟨n, e, h⟩ := form g
        obtain ⟨n', q, hn, rfl⟩ := red n
        rw [wrap] at h
        obtain ⟨e', he⟩ := rede (e + v * q)
        rw [he] at h
        rcases h with h | h
        · exact ⟨((⟨n', hn⟩, e'), false), h.symm⟩
        · exact ⟨((⟨n', hn⟩, e'), true), h.symm⟩
    rw [← Fintype.card_of_bijective hf]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have card3 : 3 ≤ Fintype.card G := by
    have h3 : 1 * 3 ≤ ν * orderOf s := Nat.mul_le_mul ν0 hk3
    rw [card, mul_assoc]; omega
  -- the two words
  let V : Set G := {u | ∃ i : ℕ, i < ν ∧ (u = 1 * (c * a) ^ i ∨ u = 1 * (c * a) ^ i * c)}
  have hV : ∀ x : G, ∃ l : ℤ, ∃ u ∈ V, x = s ^ l * u := by
    intro x
    obtain ⟨n, e, h⟩ := form x
    obtain ⟨n', q, hn, rfl⟩ := red n
    rw [wrap] at h
    rcases h with rfl | rfl
    · exact ⟨_, _, ⟨n', hn, Or.inl rfl⟩, by rw [one_mul, zpow_natCast]⟩
    · exact ⟨_, _, ⟨n', hn, Or.inr rfl⟩, by rw [one_mul, zpow_natCast, mul_assoc]⟩
  have hc' : c = a ∨ c = b ∨ c = c := Or.inr (Or.inr rfl)
  have W0 : Seg a b c s V 1 v 1 (2 * ν) := by
    have h1 := (Seg.alt (s := s) hc' (Or.inl rfl : a = a ∨ a = b ∨ a = c) 1 ν).tail v (k := 1) (by
      rw [one_mul, ← zpow_natCast, ← hv, mul_one])
    rwa [zero_add] at h1
  have W1 : Seg a b c s V 1 (v + 1) 1 (2 * ν) := by
    obtain ⟨m, hm⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
    have h1 := Seg.alt (s := s) hc' (Or.inl rfl : a = a ∨ a = b ∨ a = c) 1 m
    have h3 := Seg.letter (s := s) hc' (1 * (c * a) ^ m)
    have h4 := Seg.letter (s := s) (Or.inr (Or.inl rfl) : b = a ∨ b = b ∨ b = c) (1 * (c * a) ^ m * c)
    have h5 := ((h1.trans h3).trans h4).tail (v + 1) (k := 1) (by
      have h6 : (c * a) ^ m * (c * a) = s ^ v := by rw [← pow_succ, ← hm, ← zpow_natCast, hv]
      rw [one_mul, mul_one, zpow_add_one, ← h6]
      nth_rw 1 [hb]; simp only [mul_assoc])
    rw [show 2 * m + 1 + 1 = 2 * ν by omega, show (0 : ℤ) + 0 + 0 + (v + 1) = v + 1 by ring] at h5
    refine h5.mono ?_
    rintro u ⟨i, hi, hu⟩
    by_cases him : i = m
    · subst him
      rcases hu with hu | hu
      · exact Or.inl (Or.inr hu)
      · exact Or.inr hu
    · exact Or.inl (Or.inl ⟨i, by omega, hu⟩)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have cop : ∀ x : ℤ, ¬ (p : ℤ) ∣ x → IsCoprime x (orderOf s : ℤ) := by
    intro x h
    rw [hk, Nat.cast_pow]
    exact ((hpz.coprime_iff_not_dvd.2 h).symm).pow_right
  by_cases h3 : (p : ℤ) ∣ v
  · refine W1.ham a1 b1 c1 card.symm card3 (cop _ fun h4 => ?_) hV
    have h5 := dvd_sub h4 h3
    rw [add_sub_cancel_left] at h5
    exact hpz.not_isUnit (isUnit_of_dvd_one h5)
  · exact W0.ham a1 b1 c1 card.symm card3 (cop _ h3) hV

/-- **Theorem.** Let a finite group be generated by three distinct involutions `a, b, c`. Let the order of `a * b` be a
power of an odd prime, and let `c` invert `a * b`. Then the Cayley graph has a Hamilton cycle. Nothing is assumed about
the orders of `b * c` and `a * c`. This is part of a known theorem on honeycomb toroidal graphs. -/
theorem hamilton_invert_odd [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hab : a ≠ b) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hinv : c * (a * b) * c = (a * b)⁻¹) {p y : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hk : orderOf (a * b) = p ^ y) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ {x : G}, orderOf x = 2 → x * x = 1 := fun {x} h => by
    rw [← pow_two, ← h, pow_orderOf_eq_one]
  have ne : ∀ {x : G}, orderOf x = 2 → x ≠ 1 := fun {x} h h1 => by
    rw [h1, orderOf_one] at h; omega
  exact ham_of_invert_odd (sq ha) (sq hb) (sq hc) (ne ha) (ne hb) (ne hc) hab hgen
    (by rw [inv_eq_of_mul_eq_one_left (sq hc)]; exact hinv) hp h2 hk

/-- **Theorem.** Let a finite group be generated by three distinct involutions `a, b, c`. Let `c` invert
`t = (a * b) ^ 2`, let the order of `t` be a power of an odd prime, and let `(a * c) ^ 2` be a power of `t`. Then the
Cayley graph has a Hamilton cycle. Nothing is assumed about the order of `b * c`. -/
theorem hamilton_invert_two [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hab : a ≠ b) (hac : a ≠ c) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hinv : c * (a * b) ^ 2 * c = ((a * b) ^ 2)⁻¹) {p y : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hk : orderOf ((a * b) ^ 2) = p ^ y) (hflat : (a * c) ^ 2 ∈ Subgroup.zpowers ((a * b) ^ 2)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases Nat.even_or_odd (orderOf (a * b)) with ho | ho
  · exact hamilton_invert_flat a b c ha hb hc hab hac hgen ho hinv hp h2 hk hflat
  · -- `a * b` is a power of `(a * b) ^ 2`
    obtain ⟨q, hq⟩ := ho
    have h1 : ((a * b) ^ 2) ^ (q + 1) = a * b := by
      rw [← pow_mul, show 2 * (q + 1) = orderOf (a * b) + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
    have cc : c * c = 1 := by rw [← pow_two, ← hc, pow_orderOf_eq_one]
    have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
    refine hamilton_invert_odd a b c ha hb hc hab hgen ?_ hp h2 (y := y) ?_
    · have h3 : (c * (a * b) ^ 2 * c⁻¹) ^ (q + 1) = c * ((a * b) ^ 2) ^ (q + 1) * c⁻¹ := conj_pow
      rw [h1, ci, hinv, inv_pow, h1] at h3
      exact h3.symm
    · rw [← hk, orderOf_pow, Nat.Coprime.gcd_eq_one, Nat.div_one]
      exact Nat.coprime_two_right.2 ⟨q, hq⟩

end SquareNormal

#print axioms SquareNormal.hamilton_invert_odd
#print axioms SquareNormal.hamilton_invert_two
