import EvenRefl.Flag
import EvenChain.Alg
import EvenTwins.Alg
import ReflDense.Few
import EvenRefl.Cycle

/-! `D ∩ aDa = {1, r}` with `r = (cb)ⁿb`, where `2n = |bc|` is allowed: the hexagons at a point, common
neighbours, and closed chains of three hexagons. -/

namespace EvenFull

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure ColCommon)
open EvenRefl (Fl)
open EvenChain (zpow_small no_ring)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H E xb xc

/-- The points `S_j` are different. -/
lemma fl_num {u : G} {j l : ℕ} (hj : j < orderOf (c * b)) (hl : l < orderOf (c * b)) (s : Bool)
    (h : ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) = (nb a b (u * (c * b) ^ l) s : G)) : j = l := by
  cases s
  · rcases E.flag H (x := u * (c * b) ^ j) (y := u * (c * b) ^ l) (by rw [p_pow H, p_pow H]) h with
      h1 | h1
    · exact (pow_inj hl hj h1).symm
    · have := congrArg χ h1
      rw [map_mul _ _ r, chi_pow xb xc, chi_pow xb xc, E.sg] at this
      rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
        exact absurd this (by decide)
  · rcases E.flag H (x := u * (c * b) ^ j * b) (y := u * (c * b) ^ l * b)
      (by rw [H.pb, H.pb, p_pow H, p_pow H]) h with h1 | h1
    · exact (pow_inj hl hj (mul_right_cancel h1)).symm
    · have := congrArg χ h1
      rw [map_mul _ _ r, chi_b xb, chi_b xb, chi_pow xb xc, chi_pow xb xc, E.sg] at this
      rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
        exact absurd this (by decide)

/-- Hexagon `j` contains `S_j` and `S_{j-n}`. -/
lemma fl_flip {u : G} {j l : ℕ} (hj : j < orderOf (c * b)) (hl : l < orderOf (c * b))
    (h : ((nb a b (u * (c * b) ^ j) false : G) : G ⧸ D) = (nb a b (u * (c * b) ^ l) true : G)) :
    l = j + n ∨ l + orderOf (c * b) = j + n := by
  have hn := E.nm
  have h1 : u * (c * b) ^ l = u * (c * b) ^ (j + n) := by
    rcases E.flag H (x := u * (c * b) ^ j) (y := u * (c * b) ^ l * b)
      (by rw [H.pb, p_pow H, p_pow H]) h with h1 | h1
    · have := congrArg χ h1
      rw [chi_b xb, chi_pow xb xc, chi_pow xb xc] at this
      rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
        exact absurd this (by decide)
    · rw [E.eq] at h1
      refine mul_right_cancel (b := b) ?_
      rw [h1, pow_add]; simp only [mul_assoc]
  rcases Nat.lt_or_ge (j + n) (orderOf (c * b)) with h2 | h2
  · exact Or.inl (pow_inj hl h2 h1)
  · right
    rw [show j + n = (j + n - orderOf (c * b)) + orderOf (c * b) by omega, pow_add,
      pow_orderOf_eq_one, mul_one] at h1
    have := pow_inj hl (by omega) h1
    omega


end

section
variable [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H xa xb xc E

/-- Common neighbours of adjacent points are solutions of `((cb)ᵉar)³ = 1`. -/
lemma col_sol [NeZero (orderOf (c * b))] :
    ColCommon a D (ReflDense.solZ (c * b) (a * r) (orderOf (c * b))).card := by
  rintro _ _ ⟨x, rfl, rfl⟩
  set S := ReflDense.solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have h : {p | Nb a D (x : G ⧸ D) p ∧ Nb a D ((x * a : G) : G ⧸ D) p} ⊆
      ((S.image fun e => ((x * (c * b) ^ (e.val : ℤ) * a : G) : G ⧸ D) : Finset (G ⧸ D)) :
        Set (G ⧸ D)) := by
    rintro p ⟨⟨z, h1, h2⟩, h3⟩
    have hd := QuotientGroup.eq.1 h1.symm
    obtain ⟨e, he⟩ := E.pt H (u := x) hd
    rw [mul_inv_cancel_left, h2] at he
    have hv : (c * b) ^ (((e : ZMod (orderOf (c * b))).val : ℕ) : ℤ) = (c * b) ^ e := by
      rw [ZMod.val_intCast, zpow_mod_orderOf]
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(e : ZMod (orderOf (c * b))), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [hv, he]⟩
    have h4 := E.tri H xa xb xc (u := x) (e := e) (by rw [← he]; exact h3)
    unfold ReflDense.Sol
    rw [zpow_neg, hv, ← zpow_neg]; exact h4
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le

end

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H E

lemma W_true : W a b true = (c * b) ^ (-(n : ℤ)) * (a * r) := by
  rw [E.com, E.eq, zpow_neg, zpow_natCast]; simp [W, mul_assoc]

lemma W_false : W a b false = a * r * (c * b) ^ (n : ℤ) := by
  have h : W a b false = (W a b true)⁻¹ := (W_inv H true).symm
  have ix : (a * r)⁻¹ = a * r := inv_eq_of_mul_eq_one_left (E.xx H)
  rw [h, W_true H E, mul_inv_rev, ix, zpow_neg, inv_inv]

lemma sol_pure {u : ℤ} (h : Pure a b c u) : ReflDense.Sol (c * b) (a * r) (u - n) := by
  refine ReflDenseEven.sol_of_cube (E.xx H) ?_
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
  have h1 := E.conj_a H z
  rw [h] at h1
  have h2 := E.rot H xa xb xc (-z) (by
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
  exact ⟨(E.eq3 H xa xb xc h1).symm, E.eq3 H xa xb xc h⟩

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
    (E : Fl a b c D χ r n) {j : ℤ} {t : ℕ} (t0 : 0 < t)
    (hj : ∀ k : ℤ, Pure a b c (j + t * k)) {p q : ℕ} (p0 : 0 < p) (hq : Odd q)
    (h1 : Pure a b c p) (h2 : Pure a b c q) (h3 : Pure a b c (p + q : ℕ))
    (hm : t * p < orderOf (c * b)) : False := by
  have xx := E.xx H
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



/-- **A progression of odd pure numbers** `j + tk` does not exist if `t² < |bc|`. -/
theorem even_of_progression [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (E : Fl a b c D χ r n) {j t : ℕ} (t0 : 0 < t)
    (hj : ∀ k : ℤ, Pure a b c ((j : ℤ) + t * k)) (hm : t * t < orderOf (c * b)) : Even j := by
  by_contra ho
  have xx := E.xx H
  have s0 := sol_pure H E (hj 0)
  have s1 := sol_pure H E (hj 1)
  have s2 := sol_pure H E (hj 2)
  have cm := s0.comm xx (e' := (j : ℤ) + t * 1 - n) (d := (t : ℤ))
    (by rw [show (j : ℤ) + t * 0 - n + t = j + t * 1 - n by ring]; exact s1) s1
    (by rw [show (j : ℤ) + t * 1 - n + t = j + t * 2 - n by ring]; exact s2)
  rw [show (j : ℤ) + (t : ℤ) * 1 - n - (j + t * 0 - n) = t by ring] at cm
  have sn : ReflDense.Sol (c * b) (a * r) (n : ℤ) := by
    have := (sol_pure H E (pure_zero H E)).neg xx
    rwa [show -((0 : ℤ) - n) = n by ring] at this
  have h := EvenTwins.pow_sq_eq_one xx (free_rel H xa xb xc E) sn s0
    (by rw [show (j : ℤ) + t * 0 - n + t = j + t * 1 - n by ring]; exact s1) cm
    (by
      rw [show (j : ℤ) + t * 0 - n + n = (j : ℤ) by ring]
      exact (Int.odd_coe_nat j).2 (Nat.not_even_iff_odd.1 ho))
  have h5 : (c * b) ^ (t * t) = 1 := by rw [← zpow_natCast]; push_cast; exact h
  exact absurd (Nat.le_of_dvd (Nat.mul_pos t0 t0) (orderOf_dvd_of_pow_eq_one h5)) (not_le.2 hm)


/-- Common neighbours in `G` and in a quotient by a subgroup of `D`. -/
lemma col_up {Q : Type u} [Group Q] {π : G →* Q} [Finite G] (hπ : Function.Surjective π) (hK : π.ker ≤ D)
    {L : ℕ} (hL : ColCommon (π a) (D.map π) L) : ColCommon a D L := by
  have : Finite Q := Finite.of_surjective _ hπ
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points hπ hK
  have hnb : ∀ p q, Nb a D p q → Nb (π a) (D.map π) (φ p) (φ q) := by
    rintro _ _ ⟨z, rfl, rfl⟩
    exact ⟨π z, (hφ z).symm, by rw [← map_mul]; exact (hφ _).symm⟩
  intro p q hpq
  refine le_trans ?_ (hL _ _ (hnb _ _ hpq))
  rw [← Set.ncard_image_of_injective _ φ.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
  exact ⟨hnb _ _ h1, hnb _ _ h2⟩

end EvenFull
