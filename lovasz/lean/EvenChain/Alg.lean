import ReflDenseEven.Points
import SmallTurns.Heal
import Dense.RingOrder

/-! Closed chains of three hexagons if `D ∩ aDa = {1, r}`: all of them are pure, and two odd pure
numbers have no pure sum if there is a progression of pure numbers. -/

namespace EvenChain

open HardCase PathTheorem OddOrders ShortChains SmallTurns
open ReflDense (Sol conj_pow)
open Dense (Pure)

section
variable {G : Type*} [Group G] {s x : G}

/-- **No rings.** -/
theorem no_ring (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) {e t p q : ℤ}
    (h0 : Sol s x e) (h1 : Sol s x (e + t)) (c : Commute ((x * s * x) ^ t) (s ^ t))
    (c' : Commute ((x * s * x) ^ p) (s ^ (2 * q + 1))) : s ^ (t * p) = 1 := by
  have sh := h0.shift hx h1
  have vz : ∀ z : ℤ, (x * s * x) ^ z = x * s ^ z * x := fun z => (conj_pow hx z).symm
  have xx : ∀ y : G, x * (x * y * x) * x = y := fun y => by
    rw [show x * (x * y * x) * x = x * x * y * (x * x) by group, hx, one_mul, mul_one]
  have xc : ∀ y z : G, x * (y * z) * x = x * y * x * (x * z * x) := fun y z => by
    rw [show x * y * x * (x * z * x) = x * y * (x * x) * z * x by group, hx]; group
  have e1 : s ^ (-e) * (x * s * x) ^ t * s ^ e = ((x * s * x) ^ t)⁻¹ * (s ^ t)⁻¹ := by
    have h := congrArg (fun y => x * y * x) sh
    simp only [xc, ← zpow_neg] at h
    rw [vz (-e), vz e, vz (-t), xx, xx, xx, ← vz, ← vz] at h
    rw [h, zpow_neg, zpow_neg]
  set v := x * s * x with hv
  set V := v ^ t with hV
  set A := s ^ t with hA
  have sA : s ^ (-e) * A * s ^ e = A := by
    rw [hA, ← zpow_add, ← zpow_add]; congr 1; ring
  -- `s²ᵉ` commutes with `vᵗ`
  have e2 : Commute (s ^ (2 * e)) V := by
    have h : s ^ (-e) * (s ^ (-e) * V * s ^ e) * s ^ e = V := by
      calc s ^ (-e) * (s ^ (-e) * V * s ^ e) * s ^ e = s ^ (-e) * (V⁻¹ * A⁻¹) * s ^ e := by rw [e1]
        _ = (s ^ (-e) * V * s ^ e)⁻¹ * (s ^ (-e) * A * s ^ e)⁻¹ := by group
        _ = A * V * A⁻¹ := by rw [e1, sA]; group
        _ = V := by rw [← c.eq, mul_inv_cancel_right]
    have h2 : s ^ (2 * e) = s ^ e * s ^ e := by rw [two_mul, zpow_add]
    rw [Commute, SemiconjBy, h2]
    nth_rw 1 [← h]
    rw [zpow_neg]; group
  have e3 : Commute (s ^ e) (V ^ p) := by
    have h3 : V ^ p = (v ^ p) ^ t := by rw [hV, ← zpow_mul, ← zpow_mul, mul_comm]
    have h4 : Commute (s ^ ((2 * q + 1) * e)) (V ^ p) := by
      rw [zpow_mul, h3]; exact (c'.symm.zpow_left e).zpow_right t
    have h5 : Commute (s ^ (2 * e * -q)) (V ^ p) := by
      rw [zpow_mul]; exact (e2.zpow_left (-q)).zpow_right p
    have := h4.mul_left h5
    rwa [← zpow_add, show (2 * q + 1) * e + 2 * e * -q = e by ring] at this
  have e4 : V ^ p = V ^ (-p) * A ^ (-p) := by
    have h : s ^ (-e) * V ^ p * s ^ e = (V⁻¹ * A⁻¹) ^ p := by
      rw [← e1]
      have := conj_zpow (i := p) (a := s ^ (-e)) (b := V)
      rw [← zpow_neg, neg_neg] at this; exact this.symm
    rw [mul_assoc, ← e3.eq, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at h
    rw [h, c.inv_inv.mul_zpow, inv_zpow, inv_zpow, zpow_neg, zpow_neg]
  have e5 : x * s ^ (t * (2 * p)) * x = s ^ (t * -p) := by
    rw [← vz, zpow_mul v t, zpow_mul s t, ← hV, ← hA, two_mul, zpow_add]
    nth_rw 1 [e4]
    rw [(c.zpow_zpow (-p) (-p)).eq, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have e6 := hr _ _ e5
  rw [e6, mul_one, hx, mul_neg, zpow_neg] at e5
  exact inv_eq_one.1 e5.symm

end

section
variable {G : Type*} [Group G]

/-- Equal powers with a small difference of the exponents. -/
lemma zpow_small {s : G} {A B : ℤ} (h : s ^ A = s ^ B) (h1 : B - A < 2 * orderOf s)
    (h2 : A - B < 2 * orderOf s) : B = A ∨ B = A + orderOf s ∨ A = B + orderOf s := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 (zpow_eq_zpow_iff_modEq.1 h))
  have k1 : k < 2 := by nlinarith
  have k2 : -2 < k := by nlinarith
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> omega

variable {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {n : ℕ}

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Reflection.Fl a b c D χ r n)
include H E

lemma toE : EvenRefl.Fl a b c D χ r n := ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩

lemma W_true : W a b true = (c * b) ^ (-(n : ℤ)) * (a * r) := by
  rw [E.com, E.eq, zpow_neg, zpow_natCast]; simp [W, mul_assoc]

lemma W_false : W a b false = a * r * (c * b) ^ (n : ℤ) := by
  have h : W a b false = (W a b true)⁻¹ := (W_inv H true).symm
  have ix : (a * r)⁻¹ = a * r := inv_eq_of_mul_eq_one_left ((toE H E).xx H)
  rw [h, W_true H E, mul_inv_rev, ix, zpow_neg, inv_inv]

lemma sol_pure {u : ℤ} (h : Pure a b c u) : Sol (c * b) (a * r) (u - n) := by
  refine ReflDenseEven.sol_of_cube ((toE H E).xx H) ?_
  have h2 : (c * b) ^ (u - n) * (a * r) = (c * b) ^ u * (b * a) := by
    have := W_true H E
    simp only [W, ite_true] at this
    rw [this, sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
  rw [h2]; exact h

lemma pure_zero : Pure a b c 0 := by
  have h : b * a * b * (a * b * a) = 1 := by
    rw [H.braid]
    have : b * a * b * (b * a * b) = b * a * (b * b) * a * b := by simp only [mul_assoc]
    rw [this, H.b2, mul_one, H.aa, H.b2]
  unfold Dense.Pure
  rw [zpow_zero, one_mul, ← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

include xa xb xc

lemma free_rel (z w : ℤ) (h : a * r * (c * b) ^ z * (a * r) = (c * b) ^ w) : (c * b) ^ z = 1 := by
  have h1 := (toE H E).conj_a H z
  rw [h] at h1
  have h2 := (toE H E).rot H xa xb xc (-z) (by
    rw [← h1]; exact Subgroup.zpow_mem _ (mul_mem H.c_mem H.b_mem) _)
  rwa [zpow_neg, inv_eq_one] at h2

lemma eq_all [Finite G] {A B C : ℤ}
    (h : (c * b) ^ A * (a * r) * (c * b) ^ B * (a * r) * (c * b) ^ C * (a * r) = 1) :
    (c * b) ^ A = (c * b) ^ B ∧ (c * b) ^ A = (c * b) ^ C := by
  have h1 : (c * b) ^ B * (a * r) * (c * b) ^ C * (a * r) * (c * b) ^ A * (a * r) = 1 := by
    have : (c * b) ^ B * (a * r) * (c * b) ^ C * (a * r) * (c * b) ^ A * (a * r) =
        ((c * b) ^ A * (a * r))⁻¹ * ((c * b) ^ A * (a * r) * (c * b) ^ B * (a * r) *
          (c * b) ^ C * (a * r)) * ((c * b) ^ A * (a * r)) := by group
    rw [this, h]; group
  exact ⟨((toE H E).eq3 H xa xb xc h1).symm, (toE H E).eq3 H xa xb xc h⟩

/-- **A chain with two small turns next to each other**: all turns are equal, or two of them are and
the third one is not small. -/
lemma tc_small [Finite G] {y p q T : ℕ} {s₁ s₂ : Bool} (T0 : 0 < T) (T1 : T ≤ orderOf (c * b))
    (R : (c * b) ^ p * W a b true * (c * b) ^ q * W a b s₁ * (c * b) ^ T * W a b s₂ = 1)
    (p0 : 0 < p) (hp : p ≤ y)
    (hq : q ≤ y) (nl : 4 * y < n) (nh : n + 4 * y < orderOf (c * b)) :
    (s₁ = true ∧ s₂ = true ∧ p = q ∧ T = q ∧ Pure a b c q) ∨
      (s₁ = false ∧ s₂ = false ∧ p = q ∧ T + n = q + orderOf (c * b)) := by
  have w1 := W_true H E
  have w2 := W_false H E
  have key : ∀ {A B C : ℤ}, (c * b) ^ A * (a * r) * (c * b) ^ B * (a * r) * (c * b) ^ C * (a * r) = 1 →
      B - A < 2 * orderOf (c * b) → A - B < 2 * orderOf (c * b) → C - A < 2 * orderOf (c * b) →
      A - C < 2 * orderOf (c * b) → (B = A ∨ B = A + orderOf (c * b) ∨ A = B + orderOf (c * b)) ∧
      (C = A ∨ C = A + orderOf (c * b) ∨ A = C + orderOf (c * b)) := fun h h1 h2 h3 h4 => by
    obtain ⟨e1, e2⟩ := eq_all H xa xb xc E h
    exact ⟨zpow_small e1 h1 h2, zpow_small e2 h3 h4⟩
  have cj : ∀ {u z : G}, u * z = 1 → z * u = 1 := fun h => mul_eq_one_iff_eq_inv.2
    (eq_inv_of_mul_eq_one_right h)
  cases s₁ <;> cases s₂
  · have := key (A := (p : ℤ)) (B := q) (C := (n : ℤ) + T) (by
      rw [w1, w2, ← mul_assoc] at R
      have R := cj (u := (c * b) ^ p * (c * b) ^ (-(n : ℤ)) * (a * r) * (c * b) ^ q *
        (a * r * (c * b) ^ (n : ℤ)) * (c * b) ^ T * (a * r)) (z := (c * b) ^ (n : ℤ))
        (by rw [← R]; simp only [mul_assoc])
      rw [← R, zpow_add]
      simp only [zpow_natCast, zpow_neg]
      have e : (c * b) ^ n * ((c * b) ^ p * ((c * b) ^ n)⁻¹) = (c * b) ^ p := by
        rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_inv_cancel_right]
      calc _ = (c * b) ^ p * (a * r) * (c * b) ^ q * (a * r) * ((c * b) ^ n * (c * b) ^ T) * (a * r) :=
            rfl
        _ = ((c * b) ^ n * ((c * b) ^ p * ((c * b) ^ n)⁻¹)) * (a * r) * (c * b) ^ q * (a * r) *
            ((c * b) ^ n * (c * b) ^ T) * (a * r) := by rw [e]
        _ = _ := by simp only [mul_assoc]) (by omega) (by omega) (by omega) (by omega)
    exact Or.inr ⟨rfl, rfl, by omega, by omega⟩
  · have := key (A := (p : ℤ) - n) (B := q) (C := (T : ℤ)) (by
      rw [w1, w2] at R
      rw [← R, sub_eq_add_neg, zpow_add]
      simp only [zpow_natCast, zpow_neg]
      have e : (c * b) ^ n * ((c * b) ^ T * ((c * b) ^ n)⁻¹) = (c * b) ^ T := by
        rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_inv_cancel_right]
      calc _ = (c * b) ^ p * ((c * b) ^ n)⁻¹ * (a * r) * (c * b) ^ q * (a * r) *
            ((c * b) ^ n * ((c * b) ^ T * ((c * b) ^ n)⁻¹)) * (a * r) := by rw [e]
        _ = _ := by simp only [mul_assoc]) (by omega) (by omega) (by omega) (by omega)
    omega
  · have := key (A := (p : ℤ)) (B := (q : ℤ) - n) (C := (T : ℤ)) (by
      rw [w1, w2] at R
      have R := cj (u := (c * b) ^ p * ((c * b) ^ (-(n : ℤ)) * (a * r)) * (c * b) ^ q *
        ((c * b) ^ (-(n : ℤ)) * (a * r)) * (c * b) ^ T * (a * r)) (z := (c * b) ^ (n : ℤ))
        (by rw [← R]; simp only [mul_assoc])
      rw [← R, sub_eq_add_neg, zpow_add]
      simp only [zpow_natCast, zpow_neg]
      have e : (c * b) ^ n * ((c * b) ^ p * ((c * b) ^ n)⁻¹) = (c * b) ^ p := by
        rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_inv_cancel_right]
      calc _ = ((c * b) ^ n * ((c * b) ^ p * ((c * b) ^ n)⁻¹)) * (a * r) *
            ((c * b) ^ q * ((c * b) ^ n)⁻¹) * (a * r) * (c * b) ^ T * (a * r) := by rw [e]
        _ = _ := by simp only [mul_assoc]) (by omega) (by omega) (by omega) (by omega)
    omega
  · have := key (A := (p : ℤ) - n) (B := (q : ℤ) - n) (C := (T : ℤ) - n) (by
      rw [w1] at R
      rw [← R]
      simp only [sub_eq_add_neg, zpow_add, zpow_natCast, mul_assoc])
      (by omega) (by omega) (by omega) (by omega)
    obtain rfl : p = q := by omega
    obtain rfl : T = p := by omega
    refine Or.inl ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold Dense.Pure
    rw [← R, zpow_natCast]
    simp only [W, ite_true, pow_succ, pow_zero, one_mul, mul_assoc]

end

/-- **Two odd pure numbers with a pure sum** do not exist, if the numbers `j + tk` are pure. -/
theorem no_ring_pure [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : Reflection.Fl a b c D χ r n) {j : ℤ} {t : ℕ} (t0 : 0 < t)
    (hj : ∀ k : ℤ, Pure a b c (j + t * k)) {p q : ℕ} (p0 : 0 < p) (hq : Odd q)
    (h1 : Pure a b c p) (h2 : Pure a b c q) (h3 : Pure a b c (p + q : ℕ))
    (hm : t * p < orderOf (c * b)) : False := by
  have xx := (toE H E).xx H
  have hr := free_rel H xa xb xc E
  have s0 := sol_pure H E (hj 0)
  have s1 := sol_pure H E (hj 1)
  have s2 := sol_pure H E (hj 2)
  have cm := s0.comm xx (e' := j + t * 1 - n) (d := (t : ℤ))
    (by rw [show j + t * 0 - n + t = j + t * 1 - n by ring]; exact s1) s1
    (by rw [show j + t * 1 - n + t = j + t * 2 - n by ring]; exact s2)
  rw [show j + (t : ℤ) * 1 - n - (j + t * 0 - n) = t by ring] at cm
  have cp := (sol_pure H E (pure_zero H E)).comm xx (e' := (p : ℤ) - n) (d := (q : ℤ))
    (by rw [show (0 : ℤ) - n + q = q - n by ring]; exact sol_pure H E h2) (sol_pure H E h1)
    (by rw [show (p : ℤ) - n + q = ((p + q : ℕ) : ℤ) - n by push_cast; ring]; exact sol_pure H E h3)
  rw [show (p : ℤ) - n - (0 - n) = p by ring] at cp
  obtain ⟨u, hu⟩ := hq
  have := no_ring xx hr (e := j + t * 0 - n) (t := (t : ℤ)) (p := (p : ℤ)) (q := (u : ℤ)) s0
    (by rw [show j + t * 0 - n + t = j + t * 1 - n by ring]; exact s1) cm
    (by rw [hu] at cp; push_cast at cp; exact cp)
  have h5 : (c * b) ^ (t * p) = 1 := by rw [← zpow_natCast]; push_cast; exact this
  exact absurd (Nat.le_of_dvd (Nat.mul_pos t0 p0) (orderOf_dvd_of_pow_eq_one h5)) (not_le.2 hm)

end

end EvenChain
