import LargeOdd.Near

/-! Lemmas P and R of `lovasz/large_odd/LARGE_ODD.md`: when the bound of Theorem N is large. -/

namespace LargeOdd

universe u

open Finset HardCase FaceAny
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- Condition (C): for a prime `p` dividing `m = |bc|` and some `0 < i < m`, `(bc)^i` commutes with
`a (bc)^(m/p) a`. -/
def CondC (a b c : G) : Prop := ∃ p ∈ (orderOf (b * c)).primeFactors, ∃ i, 0 < i ∧ i < orderOf (b * c) ∧
  Commute ((b * c) ^ i) (a * (b * c) ^ (orderOf (b * c) / p) * a)

/-- Condition (R): for a prime `p` dividing `m = |bc|` and `k = |abac|` and some `0 < i < m`,
`a (bc)^i bab` commutes with `(bc)^(m/p)`. -/
def CondR (a b c : G) : Prop := ∃ p, p.Prime ∧ p ∣ orderOf (b * c) ∧ p ∣ orderOf (a * b * a * c) ∧
  ∃ i, 0 < i ∧ i < orderOf (b * c) ∧
    Commute (a * (b * c) ^ i * b * a * b) ((b * c) ^ (orderOf (b * c) / p))

lemma cp_eq_one (hm : 0 < orderOf (b * c)) (hC : ¬ CondC a b c) {p : ℕ}
    (hp : p ∈ (orderOf (b * c)).primeFactors) : cp a b c p ≤ 1 := by
  rw [cp]
  refine (card_le_card fun i hi => ?_).trans (card_singleton 0).le
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  rw [mem_singleton]
  by_contra h
  exact hC ⟨p, hp, i, Nat.pos_of_ne_zero h, mem_range.1 h1, h2⟩

lemma cSum_le (hm : 0 < orderOf (b * c)) (hC : ¬ CondC a b c) :
    cSum a b c ≤ (orderOf (b * c)).primeFactors.card := by
  rw [cSum, card_eq_sum_ones]
  exact sum_le_sum fun p hp => cp_eq_one hm hC hp

/-- The powers of `bc` that commute with `a (bc)^(m/p) a` are those with exponents divisible by some `i`. -/
lemma cp_mul_le (hm : 0 < orderOf (b * c)) (p : ℕ) : ∃ i, 0 < i ∧ i ∣ orderOf (b * c) ∧
    cp a b c p * i ≤ orderOf (b * c) ∧ Commute ((b * c) ^ i) (a * (b * c) ^ (orderOf (b * c) / p) * a) := by
  set m := orderOf (b * c) with hmd
  set w := a * (b * c) ^ (m / p) * a with hw
  have hex : ∃ i, 0 < i ∧ Commute ((b * c) ^ i) w := ⟨m, hm, by rw [hmd, pow_orderOf_eq_one]; exact Commute.one_left _⟩
  set i := Nat.find hex with hi
  obtain ⟨h0, h1⟩ : 0 < i ∧ Commute ((b * c) ^ i) w := Nat.find_spec hex
  have hsub : ∀ x y : ℕ, x ≤ y → Commute ((b * c) ^ x) w → Commute ((b * c) ^ y) w → Commute ((b * c) ^ (y - x)) w := by
    intro x y hxy hx hy
    rw [pow_sub _ hxy]
    exact hy.mul_left hx.inv_left
  have hmin : ∀ x, x < i → Commute ((b * c) ^ x) w → x = 0 := fun x hx h => by
    by_contra h'
    exact Nat.find_min hex hx ⟨Nat.pos_of_ne_zero h', h⟩
  have hd : i ∣ m := by
    refine Nat.dvd_of_mod_eq_zero (hmin _ (Nat.mod_lt _ h0) ?_)
    have h2 := hsub (i * (m / i)) m (Nat.mul_div_le _ _) (by rw [pow_mul]; exact h1.pow_left _)
      (by rw [hmd, pow_orderOf_eq_one]; exact Commute.one_left _)
    have h3 := Nat.div_add_mod m i
    rwa [show m - i * (m / i) = m % i by omega] at h2
  refine ⟨i, h0, hd, ?_, h1⟩
  have hc : cp a b c p ≤ (range (m / i)).card := by
    refine card_le_card_of_injOn (fun x => x / i) (fun x hx => ?_) fun x hx y hy h => ?_
    · exact mem_coe.2 (mem_range.2 (Nat.div_lt_div_of_lt_of_dvd hd (mem_range.1 (mem_filter.1 (mem_coe.1 hx)).1)))
    · have hx := (mem_filter.1 (mem_coe.1 hx)).2
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      have h : x / i = y / i := h
      have h2 := Nat.div_add_mod x i
      have h3 := Nat.div_add_mod y i
      have h4 := Nat.mod_lt x h0
      have h5 := Nat.mod_lt y h0
      rw [h] at h2
      rcases le_total x y with h6 | h6
      · have := hmin _ (by omega) (hsub x y h6 hx hy); omega
      · have := hmin _ (by omega) (hsub y x h6 hy hx); omega
  rw [card_range] at hc
  exact (Nat.mul_le_mul_right _ hc).trans (Nat.div_mul_le_self _ _)

/-- **Lemma C** of `LARGE_ODD.md`: if `m > 12(ω + 1)` and more than `m/12 - 1` is the sum of the `c_p`, then
(C) holds with a small exponent `i ≤ mω/(m/12 - 1)`. -/
theorem condC_of_cSum (hm : 12 * ((orderOf (b * c)).primeFactors.card + 1) < orderOf (b * c))
    (h : orderOf (b * c) < 12 * (1 + cSum a b c)) :
    ∃ p ∈ (orderOf (b * c)).primeFactors, ∃ i, 0 < i ∧ i < orderOf (b * c) ∧
      i * (orderOf (b * c) - 12) ≤ 12 * (orderOf (b * c) * (orderOf (b * c)).primeFactors.card) ∧
      Commute ((b * c) ^ i) (a * (b * c) ^ (orderOf (b * c) / p) * a) := by
  set m := orderOf (b * c) with hmd
  set ω := m.primeFactors.card with hω
  obtain ⟨p, hp, h1⟩ : ∃ p ∈ m.primeFactors, m - 12 < 12 * (ω * cp a b c p) := by
    by_contra hcon
    push Not at hcon
    have h2 : ω * (12 * cSum a b c) ≤ ω * (m - 12) := by
      calc _ = ∑ p ∈ m.primeFactors, 12 * (ω * cp a b c p) := by
            rw [cSum, ← hmd, mul_sum, mul_sum]; exact sum_congr rfl fun p _ => by ring
        _ ≤ m.primeFactors.card • (m - 12) := sum_le_card_nsmul _ _ _ hcon
        _ = _ := by rw [smul_eq_mul]
    have hω0 : 0 < ω := by
      rcases Nat.eq_zero_or_pos ω with h0 | h0
      · exfalso
        have : cSum a b c = 0 := by rw [cSum, ← hmd, card_eq_zero.1 h0, sum_empty]
        omega
      · exact h0
    have := Nat.le_of_mul_le_mul_left h2 hω0
    omega
  obtain ⟨i, h0, hd, h2, h3⟩ := cp_mul_le (a := a) (b := b) (c := c) (by omega) p
  refine ⟨p, hp, i, h0, ?_, ?_, h3⟩
  · have h4 : 1 < cp a b c p := by
      by_contra h4
      have : ω * cp a b c p ≤ ω * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have h5 : 2 * i ≤ cp a b c p * i := Nat.mul_le_mul_right _ h4
    omega
  · calc i * (m - 12) ≤ i * (12 * (ω * cp a b c p)) := Nat.mul_le_mul_left _ h1.le
      _ = 12 * (cp a b c p * i * ω) := by ring
      _ ≤ 12 * (m * ω) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)

lemma inv3 {f : G} (x : G) (hf : f * f = 1) : (f * x * f)⁻¹ = f * x⁻¹ * f := by
  rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left hf, mul_assoc]

section
variable [Fintype G] (P : Par a b c χ)
include P

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

lemma refl_eq {q : G} (hq : q ∈ 𝔻) (hx : χ q = -1) : ∃ i < orderOf (b * c), q = (b * c) ^ i * b := by
  have hu : IsOfFinOrder (b * c) := isOfFinOrder_of_finite _
  have h1 : q * b ∈ Subgroup.zpowers (b * c) := by
    rw [← P.even_D]
    exact ⟨Subgroup.mul_mem _ hq (Subgroup.subset_closure (by simp)), by
      change χ (q * b) = 1
      rw [map_mul, hx, P.xb]; simp⟩
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).1 (hu.mem_powers_iff_mem_zpowers.2 h1)
  refine ⟨j % orderOf (b * c), Nat.mod_lt _ (orderOf_pos _), ?_⟩
  rw [pow_mod_orderOf, hj, mul_assoc, P.I.b2, mul_one]

/-- The computation in Lemma R: `f` is a reflection of `D` that inverts `y (u^(m/p))ᵃ y⁻¹`. -/
lemma condR_of (hfree : ∀ x ∈ 𝔻, a * x * a ∈ 𝔻 → x = 1) {p : ℕ} (hp : p.Prime)
    (hpm : p ∣ orderOf (b * c)) (hpk : p ∣ orderOf (turn a b c)) {f y : G} (hf : f ∈ 𝔻) (hxf : χ f = -1)
    (hy : y ∈ 𝔻)
    (h : f * (y * (a * (b * c) ^ (orderOf (b * c) / p) * a) * y⁻¹) * f =
      (y * (a * (b * c) ^ (orderOf (b * c) / p) * a) * y⁻¹)⁻¹) : CondR a b c := by
  have aa := P.I.a2
  have ff := refl_sq P hf hxf
  have hx1 : χ (y⁻¹ * f * y) = -1 := by rw [map_mul, map_mul, map_inv, hxf]; simp
  have hq : y⁻¹ * f * y ∈ 𝔻 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) hf) hy
  have qq := refl_sq P hq hx1
  set q := y⁻¹ * f * y with hqd
  set u₀ := (b * c) ^ (orderOf (b * c) / p) with hu
  have hu0 : u₀ ∈ Subgroup.zpowers (b * c) := Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hb := P.D_b_inv hu0
  have hq1 : q * (a * u₀ * a) * q = (a * u₀ * a)⁻¹ := by
    calc _ = y⁻¹ * (f * (y * (a * u₀ * a) * y⁻¹) * f) * y := by rw [hqd]; group
      _ = _ := by rw [h]; group
  -- `aqab` commutes with `u₀`
  have h1 : (a * q * a) * u₀⁻¹ * (a * q * a) = u₀ := by
    have : q * (a * u₀⁻¹ * a) * q = a * u₀ * a := by
      rw [← inv3 u₀ aa, ← hq1]
      calc _ = (q * q) * (a * u₀ * a) * (q * q) := by simp only [mul_assoc]
        _ = _ := by rw [qq, one_mul, mul_one]
    calc _ = a * (q * (a * u₀⁻¹ * a) * q) * a := by simp only [mul_assoc]
      _ = a * (a * u₀ * a) * a := by rw [this]
      _ = _ := by simp only [mul_assoc, aa, mul_one, P.aa]
  have h2 : Commute (a * q * a * b) u₀ := by
    have e : a * q * a * (a * q * a) = 1 := by
      calc _ = a * (q * (a * a) * q) * a := by simp only [mul_assoc]
        _ = 1 := by rw [aa, mul_one, qq, mul_one, aa]
    change a * q * a * b * u₀ = u₀ * (a * q * a * b)
    calc a * q * a * b * u₀ = a * q * a * (b * u₀ * b) * b := by simp only [mul_assoc, P.I.b2, mul_one]
      _ = a * q * a * u₀⁻¹ * (a * q * a * (a * q * a)) * b := by rw [hb, e, mul_one]
      _ = (a * q * a * u₀⁻¹ * (a * q * a)) * (a * q * a) * b := by simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc]
  obtain ⟨i, hi, e⟩ := refl_eq P hq hx1
  refine ⟨p, hp, hpm, hpk, i, Nat.pos_of_ne_zero fun h0 => ?_, hi, ?_⟩
  · rw [h0, pow_zero, one_mul] at e
    rw [e] at h2
    -- then `a` inverts `u₀`
    have h3 : a * u₀ * a = u₀⁻¹ := by
      have e1 : a * b * a * b = b * a := by
        rw [P.braid]; simp only [mul_assoc, P.I.b2, mul_one]
      rw [e1] at h2
      have h4 : b * a * u₀ = u₀ * (b * a) := h2
      calc a * u₀ * a = b * (b * a * u₀) * a := by simp only [mul_assoc, P.bb]
        _ = b * u₀ * b := by rw [h4]; simp only [mul_assoc, aa, mul_one]
        _ = _ := hb
    have hD : u₀ ∈ 𝔻 := by have := hu0; rw [← P.even_D] at this; exact this.1
    have h4 := hfree u₀ hD (by rw [h3]; exact Subgroup.inv_mem _ hD)
    have h5 := orderOf_dvd_of_pow_eq_one h4
    have h6 := Nat.div_lt_self (orderOf_pos (b * c)) hp.one_lt
    have h7 := Nat.div_pos (Nat.le_of_dvd (orderOf_pos _) hpm) hp.pos
    exact absurd (Nat.le_of_dvd h7 h5) (by omega)
  · rw [e] at h2
    simpa only [mul_assoc] using h2

/-- **Lemma R** of `LARGE_ODD.md`: without (R), no power of `t` other than `1` fixes a point that has a
neighbour on the loop. -/
theorem stab_le_one (hfree : ∀ x ∈ 𝔻, a * x * a ∈ 𝔻 → x = 1) (hR : ¬ CondR a b c) {Z : Finset (G ⧸ 𝔻)}
    (hZ : ∀ p, p ∈ Z → ∃ r ∈ Subgroup.zpowers (turn a b c), p = (r : G) ∨ p = (r * a : G))
    (g : G) (hg : ∃ q ∈ Z, Arc a 𝔻 (g : G ⧸ 𝔻) q) :
    (univ.filter fun r => r ∈ Subgroup.zpowers (turn a b c) ∧ g⁻¹ * r * g ∈ 𝔻).card ≤ 1 := by
  have aa := P.I.a2
  have hbD : b ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have hcD : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  refine (card_le_card fun r hr => ?_).trans (card_singleton (1 : G)).le
  obtain ⟨-, hr, h1⟩ := mem_filter.1 hr
  rw [mem_singleton]
  by_contra hne
  apply hR
  have hxr : χ r = 1 := by
    have := hr
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
    rw [map_zpow, P.xt, one_zpow]
  have h2 : g⁻¹ * r * g ∈ Subgroup.zpowers (b * c) := by
    rw [← P.even_D]
    exact ⟨h1, by change χ _ = 1; rw [map_mul, map_mul, map_inv, hxr]; simp⟩
  obtain ⟨p, hp, h3⟩ := exists_prime (orderOf_pos _) h2 (fun h => hne (by
    calc r = g * (g⁻¹ * r * g) * g⁻¹ := by group
      _ = 1 := by rw [h]; group))
  obtain ⟨hpp, hpm, -⟩ := Nat.mem_primeFactors.1 hp
  set u₀ := (b * c) ^ (orderOf (b * c) / p) with hu
  have hu0 : u₀ ∈ Subgroup.zpowers (b * c) := Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  -- the element of order `p` in `T`
  have he : g * u₀ * g⁻¹ ∈ Subgroup.zpowers (turn a b c) := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h3
    have : g * u₀ * g⁻¹ = r ^ n := by
      rw [← hn]
      have e : g⁻¹ * r * g = g⁻¹ * r * g⁻¹⁻¹ := by rw [inv_inv]
      rw [e, conj_zpow]; group
    rw [this]; exact Subgroup.zpow_mem _ hr _
  have hou : orderOf u₀ = p := by
    rw [hu, orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos _) hpm) hpp.pos).ne'
      (Nat.div_dvd_of_dvd hpm), Nat.div_div_self hpm (orderOf_pos _).ne']
  have hpk : p ∣ orderOf (turn a b c) := by
    have h4 := orderOf_dvd_of_mem_zpowers he
    have h5 : orderOf (g * u₀ * g⁻¹) = orderOf u₀ := by
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective u₀
    rwa [h5, hou] at h4
  obtain ⟨q₀, hq0, x, hx, hxq⟩ := hg
  have hd := QuotientGroup.eq.1 hx.symm
  obtain ⟨τ, hτ, hq⟩ := hZ q₀ hq0
  -- conjugation by elements of `D` inverts or fixes `u₀`
  have hconj : ∀ d ∈ 𝔻, d * u₀ * d⁻¹ = u₀ ∨ d * u₀ * d⁻¹ = u₀⁻¹ := by
    intro d hd
    rcases Int.units_eq_one_or (χ d) with h | h
    · left
      have : d ∈ Subgroup.zpowers (b * c) := by rw [← P.even_D]; exact ⟨hd, h⟩
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
      rw [hu]; group
    · right
      obtain ⟨i, -, rfl⟩ := refl_eq P hd h
      have hb := P.D_b_inv hu0
      calc _ = (b * c) ^ i * (b * u₀ * b⁻¹) * ((b * c) ^ i)⁻¹ := by group
        _ = _ := by rw [P.ib, hb, hu]; group
  have hτe : τ⁻¹ * (g * u₀ * g⁻¹) * τ = g * u₀ * g⁻¹ := by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 he
    rw [← hj]; group
  set e := g * u₀ * g⁻¹ with hed
  rcases hq with hq | hq
  · have h4 := QuotientGroup.eq.1 (hxq.trans hq)
    have hy := Subgroup.inv_mem _ h4
    set y := ((x * a)⁻¹ * τ)⁻¹ with hyd
    refine condR_of P hfree hpp hpm hpk hcD P.xc hy ?_
    have e1 : e = y * (a * ((g⁻¹ * x)⁻¹ * u₀ * (g⁻¹ * x)⁻¹⁻¹) * a) * y⁻¹ := by
      have hya : y * a = τ⁻¹ * x := by
        rw [hyd, mul_inv_rev, inv_inv]; simp only [mul_assoc, aa, mul_one]
      calc e = (τ⁻¹ * x) * ((g⁻¹ * x)⁻¹ * u₀ * (g⁻¹ * x)⁻¹⁻¹) * (τ⁻¹ * x)⁻¹ := by rw [← hτe, hed]; group
        _ = _ := by rw [← hya, mul_inv_rev y a, P.ia]; simp only [mul_assoc]
    have e2 := P.c_inv he
    rcases hconj _ (Subgroup.inv_mem _ hd) with h | h <;> rw [h] at e1
    · rw [e1] at e2; exact e2
    · rw [e1] at e2
      have e3 := congrArg (·⁻¹) e2
      simpa only [mul_inv_rev, P.ia, P.ic, inv_inv, mul_assoc] using e3
  · have h4 := QuotientGroup.eq.1 (hxq.trans hq)
    have hy := Subgroup.inv_mem _ h4
    set y := ((x * a)⁻¹ * (τ * a))⁻¹ with hyd
    refine condR_of P hfree hpp hpm hpk hbD P.xb hy ?_
    have e1 : a * e * a = y * (a * ((g⁻¹ * x)⁻¹ * u₀ * (g⁻¹ * x)⁻¹⁻¹) * a) * y⁻¹ := by
      have hya : y * a = a * τ⁻¹ * x := by
        rw [hyd, mul_inv_rev, inv_inv, mul_inv_rev, P.ia]; simp only [mul_assoc, aa, mul_one]
      calc a * e * a = (a * τ⁻¹ * x) * ((g⁻¹ * x)⁻¹ * u₀ * (g⁻¹ * x)⁻¹⁻¹) * (a * τ⁻¹ * x)⁻¹ := by
            rw [← hτe, hed]
            nth_rewrite 2 [← P.ia]
            group
        _ = _ := by rw [← hya, mul_inv_rev y a, P.ia]; simp only [mul_assoc]
    have e2 : b * (a * e * a) * b = (a * e * a)⁻¹ := by
      have h5 := P.s_inv he
      calc _ = a * ((a * b * a) * e * (a * b * a)) * a := by simp only [mul_assoc, aa, mul_one, P.aa]
        _ = _ := by rw [h5, inv3 _ aa]
    rcases hconj _ (Subgroup.inv_mem _ hd) with h | h <;> rw [h] at e1
    · rw [e1] at e2; exact e2
    · rw [e1] at e2
      have e3 := congrArg (·⁻¹) e2
      simpa only [mul_inv_rev, P.ia, P.ib, inv_inv, mul_assoc] using e3
end

/-- **Lemma P** of `LARGE_ODD.md`: if `|bc|` is an odd prime and (C) holds, the number of points is odd. -/
theorem odd_of_condC [Fintype G] (P : Par a b c χ) (hm : (orderOf (b * c)).Prime) (h2 : Odd (orderOf (b * c)))
    (hC : CondC a b c) : ¬ 4 ∣ Nat.card G := by
  have aa := P.I.a2
  set u := b * c with hu
  set m := orderOf u with hmd
  have um : u ^ m = 1 := pow_orderOf_eq_one u
  obtain ⟨p, hp, i, hi0, him, hcomm⟩ := hC
  have him : i < m := him
  rw [hm.primeFactors, mem_singleton] at hp
  rw [hp, Nat.div_self hm.pos, pow_one] at hcomm
  -- `u` commutes with `aua`
  have c1 : Commute u (a * u * a) := by
    have h1 : u ∈ Subgroup.zpowers (u ^ i) := by
      rw [mem_zpowers_pow_iff]
      exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hm).2 fun h => absurd (Nat.le_of_dvd hi0 h) (by omega)))
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
    have := hcomm.zpow_left j
    rwa [hj] at this
  have ub : b * u * b = u⁻¹ := P.D_b_inv (Subgroup.mem_zpowers _)
  -- conjugation
  have conj : ∀ {f x y : G}, f * f = 1 → Commute x y → Commute (f * x * f) (f * y * f) := by
    intro f x y hf h
    have h : x * y = y * x := h
    change _ = _
    calc f * x * f * (f * y * f) = f * (x * (f * f) * y) * f := by simp only [mul_assoc]
      _ = f * (y * (f * f) * x) * f := by rw [hf, mul_one, mul_one, h]
      _ = _ := by simp only [mul_assoc]
  set u₂ := a * u * a with hu2
  set u₃ := b * u₂ * b with hu3
  have c2 : Commute u u₃ := by
    have := conj P.I.b2 c1
    rw [ub] at this
    simpa using this.inv_left
  have a3 : a * u₃ * a = u₃⁻¹ := by
    calc a * u₃ * a = (a * b * a) * u * (a * b * a) := by rw [hu3, hu2]; simp only [mul_assoc]
      _ = b * a * (b * u * b) * a * b := by rw [P.braid]; simp only [mul_assoc]
      _ = _ := by rw [ub, hu3, hu2, inv3 _ P.I.b2, inv3 _ aa]; simp only [mul_assoc]
  have c3 : Commute u₂ u₃ := by
    have := conj aa c2
    rw [a3] at this
    simpa using this.inv_right
  let S : Set G := {u, u₂, u₃}
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    exacts [rfl, c1, c2, c1.symm, rfl, c3, c2.symm, c3.symm, rfl]
  set A := Subgroup.closure S with hA
  have mS : ∀ x ∈ S, x ∈ A := fun x hx => Subgroup.subset_closure hx
  have m1 := mS u (by simp [S])
  have m2 := mS u₂ (by simp [S])
  have m3 := mS u₃ (by simp [S])
  have hAc : ∀ x ∈ A, ∀ y ∈ A, Commute x y := by
    intro x hx y hy
    have h1 := Subgroup.closure_le_centralizer_centralizer S
    have h2 : A ≤ Subgroup.centralizer S := (Subgroup.closure_le _).2 fun x hx y hy => hcomm y hy x hx
    exact ((Subgroup.mem_centralizer_iff.1 (h1 hx)) y (h2 hy)).symm
  have hconjm : ∀ f x : G, f * f = 1 → x ^ m = 1 → (f * x * f) ^ m = 1 := by
    intro f x hf hx
    have : f * x * f = f * x * f⁻¹ := by rw [inv_eq_of_mul_eq_one_left hf]
    rw [this, conj_pow, hx]; group
  have hAm : ∀ x ∈ A, x ^ m = 1 := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x _ => x ^ m = 1) ?_ (one_pow _) ?_ ?_ hx
    · rintro x (rfl | rfl | rfl)
      exacts [um, hconjm a _ aa um, hconjm b _ P.I.b2 (hconjm a _ aa um)]
    · intro x y hx hy h1 h2
      rw [(hAc x hx y hy).mul_pow, h1, h2, one_mul]
    · intro x _ h; rw [inv_pow, h, inv_one]
  -- `A` is normal
  have hnorm : ∀ f : G, f * f = 1 → (∀ x ∈ S, f * x * f ∈ A) → f ∈ Subgroup.normalizer (A : Set G) := by
    intro f hf h
    have fi : f⁻¹ = f := inv_eq_of_mul_eq_one_left hf
    have h1 : ∀ x ∈ A, f * x * f⁻¹ ∈ A := by
      intro x hx
      refine Subgroup.closure_induction (p := fun x _ => f * x * f⁻¹ ∈ A) ?_ ?_ ?_ ?_ hx
      · intro x hx; rw [fi]; exact h x hx
      · rw [mul_one, mul_inv_cancel]; exact A.one_mem
      · intro x y _ _ h1 h2
        have := A.mul_mem h1 h2
        simpa only [mul_assoc, inv_mul_cancel_left] using this
      · intro x _ h1
        have := A.inv_mem h1
        simpa only [mul_assoc, mul_inv_rev, inv_inv] using this
    refine Subgroup.mem_normalizer_iff.2 fun x => ⟨h1 x, fun hx => ?_⟩
    have := h1 _ hx
    rw [fi] at this
    have e : f * (f * x * f) * f = x := by
      calc _ = (f * f) * x * (f * f) := by simp only [mul_assoc]
        _ = x := by rw [hf, one_mul, mul_one]
    rwa [e] at this
  have na : a ∈ Subgroup.normalizer (A : Set G) := hnorm a aa (by
    rintro x (rfl | rfl | rfl)
    · exact m2
    · have : a * u₂ * a = u := by rw [hu2]; simp only [mul_assoc, aa, mul_one, P.aa]
      rw [this]; exact m1
    · rw [a3]; exact A.inv_mem m3)
  have nb : b ∈ Subgroup.normalizer (A : Set G) := hnorm b P.I.b2 (by
    rintro x (rfl | rfl | rfl)
    · rw [ub]; exact A.inv_mem m1
    · exact m3
    · have : b * u₃ * b = u₂ := by rw [hu3]; simp only [mul_assoc, P.I.b2, mul_one, P.bb]
      rw [this]; exact m2)
  have cb : c = b * u := by rw [hu, P.bb]
  have nc : c ∈ Subgroup.normalizer (A : Set G) := by
    rw [cb]; exact Subgroup.mul_mem _ nb (Subgroup.le_normalizer m1)
  have hNtop : Subgroup.normalizer (A : Set G) = ⊤ := by
    rw [eq_top_iff, ← P.gen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [na, nb, nc]
  have hN : A.Normal := Subgroup.normalizer_eq_top_iff.1 hNtop
  have hsup : A ⊔ Subgroup.closure {a, b} = ⊤ := by
    rw [eq_top_iff, ← P.gen, Subgroup.closure_le]
    have k1 : ∀ x ∈ ({a, b} : Set G), x ∈ A ⊔ Subgroup.closure {a, b} := fun x hx =>
      Subgroup.mem_sup_right (Subgroup.subset_closure hx)
    rintro x (h | h | h) <;> rw [h]
    · exact k1 _ (by simp)
    · exact k1 _ (by simp)
    · change c ∈ A ⊔ Subgroup.closure {a, b}
      rw [cb]; exact Subgroup.mul_mem _ (k1 _ (by simp)) (Subgroup.mem_sup_left m1)
  -- an even element of order 2 does not exist
  have key : ∀ g : G, χ g = 1 → g * g = 1 → g = 1 := by
    intro g hx hg
    obtain ⟨x, hxA, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hsup ▸ Subgroup.mem_top g : g ∈ A ⊔ Subgroup.closure {a, b})
    have xA : χ x = 1 := by
      have h1 := congrArg χ (hAm x hxA)
      rw [map_pow, map_one] at h1
      rcases Int.units_eq_one_or (χ x) with h | h
      · exact h
      · rw [h, h2.neg_one_pow] at h1; exact absurd h1 (by decide)
    have hw3 : w ^ 3 = 1 := by
      have xw : χ w = 1 := by rwa [map_mul, xA, one_mul] at hx
      have ab3 : (a * b) ^ 3 = 1 := by
        calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = 1 := by rw [← P.braid, P.s2]
      obtain ⟨n, rfl | rfl⟩ := (mem_dihedral aa P.I.b2).1 hw
      · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ab3, one_zpow]
      · rw [map_mul, map_zpow, map_mul, P.xa, P.xb] at xw
        simp at xw
    have h3 : (x * w) ^ 3 ∈ A := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff x).2 hxA,
        one_mul, ← QuotientGroup.mk_pow, hw3, QuotientGroup.mk_one]
    have h4 : (x * w) ^ 3 = x * w := by rw [pow_succ, pow_two, hg, one_mul]
    rw [h4] at h3
    have h5 := hAm _ h3
    obtain ⟨n, hn⟩ := h2
    rw [hn, pow_succ, pow_mul, pow_two, hg, one_pow, one_mul] at h5
    exact h5
  intro h4
  have hker : Nat.card χ.ker * 2 = Nat.card G := by
    have h1 := Subgroup.card_mul_index χ.ker
    have h3 : χ.ker.index = 2 := by
      rw [Subgroup.index_ker]
      have : χ.range = ⊤ := by
        rw [eq_top_iff]
        intro z _
        rcases Int.units_eq_one_or z with rfl | rfl
        · exact one_mem _
        · exact ⟨a, P.xa⟩
      rw [this]; simp
    rw [h3] at h1; exact h1
  have h5 : 2 ∣ Nat.card χ.ker := by omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h5
  have h6 := pow_orderOf_eq_one z
  rw [hz, pow_two] at h6
  have h7 := key z.1 z.2 (by simpa using congrArg Subtype.val h6)
  have h8 : z = 1 := Subtype.ext h7
  rw [h8, orderOf_one] at hz
  omega

end LargeOdd
