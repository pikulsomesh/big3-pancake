import MixedLow.PureSets
import MixedLow.Bands

/-! **Modulo an odd `m ≥ 3.7 · 10¹¹` there are few pure values between `0` and `x`, and few mixed chains
with a third turn below `x`**, if there is no mixed value between `-x` and `x` and no pure value between
`-x` and `0`. -/

namespace MixedLow

open Finset Dense DenseSharp SmallTurns HardCase
open scoped Classical

/-- `V³ ≤ m V + m² f(m)` gives a small `V`, by arithmetic. -/
lemma mixed_small {m V : ℕ} (hodd : Odd m) (hm : 37 * 10 ^ 10 ≤ m)
    (h : (V : ℝ) ^ 3 ≤ m * V + m ^ 2 * fs m) : (668 * V : ℝ) < 911 / 1000 * m := by
  by_contra hc
  push Not at hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast hodd.pos
  have hmR : (37 * 10 ^ 10 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 911 / 668000 := ⟨_, rfl⟩
  have h1 : κ * m ≤ V := by rw [hκ]; linarith
  have κ0 : 0 < κ := by rw [hκ]; norm_num
  -- `V² - m` is at least `κ² m² - m`, and `m ≤ ρ κ² m²`
  have h2 : (m : ℝ) ≤ 2 / 1000000 * (κ ^ 2 * m ^ 2) := by
    have : (1 : ℝ) ≤ 2 / 1000000 * κ ^ 2 * m := by
      calc (1 : ℝ) ≤ 2 / 1000000 * κ ^ 2 * (37 * 10 ^ 10) := by rw [hκ]; norm_num
        _ ≤ _ := by gcongr
    calc (m : ℝ) = 1 * m := (one_mul _).symm
      _ ≤ (2 / 1000000 * κ ^ 2 * m) * m := by gcongr
      _ = _ := by ring
  have h3 : κ ^ 2 * (m : ℝ) ^ 2 ≤ V ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
  have h4 : κ * m * (999998 / 1000000 * (κ ^ 2 * m ^ 2)) ≤ V * ((V : ℝ) ^ 2 - m) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have h5 : (m : ℝ) ^ 2 * (999998 / 1000000 * κ ^ 3 * m) ≤ m ^ 2 * fs m := by
    calc _ = κ * m * (999998 / 1000000 * (κ ^ 2 * m ^ 2)) := by ring
      _ ≤ V * ((V : ℝ) ^ 2 - m) := h4
      _ = (V : ℝ) ^ 3 - m * V := by ring
      _ ≤ _ := by linarith
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  have h7 : (999998 / 1000000 * κ ^ 3 * m) ^ 5 ≤ 1902 * (m : ℝ) :=
    (pow_le_pow_left₀ (by positivity) h6 5).trans (fs_bound hodd)
  have h8 : (m : ℝ) * ((999998 / 1000000 * κ ^ 3) ^ 5 * m ^ 4) ≤ m * 1902 := by
    calc _ = (999998 / 1000000 * κ ^ 3 * m) ^ 5 := by ring
      _ ≤ _ := h7
      _ = _ := by ring
  have h9 := le_of_mul_le_mul_left h8 m0
  have h10 : (37 * 10 ^ 10 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hmR 4
  have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ (999998 / 1000000 * κ ^ 3) ^ 5)
  have h12 : (1902 : ℝ) < (999998 / 1000000 * κ ^ 3) ^ 5 * (37 * 10 ^ 10) ^ 4 := by rw [hκ]; norm_num
  linarith

/-- `U ≤ 1 + √(2m) h(m)` gives a small `U`, by arithmetic. -/
lemma pure_small {m U : ℕ} (hodd : Odd m) (hm : 37 * 10 ^ 10 ≤ m)
    (h : (U : ℝ) ≤ 1 + √((2 * m : ℕ) : ℝ) * hs m) :
    (1974 * U + 1000000 : ℝ) < 89 / 1000 * m := by
  by_contra hc
  push Not at hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast hodd.pos
  have hmR : (37 * 10 ^ 10 : ℝ) ≤ m := by exact_mod_cast hm
  have hh := hs_nonneg m
  have h1 : 88996 / 1974000000 * (m : ℝ) ≤ √((2 * m : ℕ) : ℝ) * hs m := by linarith
  have h2 : (88996 / 1974000000 * m : ℝ) ^ 16 ≤ (2 * m) ^ 8 * (1015000000 * m) := by
    calc _ ≤ (√((2 * m : ℕ) : ℝ) * hs m) ^ 16 := pow_le_pow_left₀ (by positivity) h1 16
      _ = (√((2 * m : ℕ) : ℝ) ^ 2) ^ 8 * hs m ^ 16 := by ring
      _ = (2 * m) ^ 8 * hs m ^ 16 := by rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs_bound hodd) (by positivity)
  have h4 : (m : ℝ) ^ 9 * ((88996 / 1974000000) ^ 16 * m ^ 7) ≤ m ^ 9 * (2 ^ 8 * 1015000000) := by
    calc _ = (88996 / 1974000000 * m : ℝ) ^ 16 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have h6 : (37 * 10 ^ 10 : ℝ) ^ 7 ≤ (m : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hmR 7
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (88996 / 1974000000) ^ 16)
  have h8 : (2 ^ 8 * 1015000000 : ℝ) < (88996 / 1974000000) ^ 16 * (37 * 10 ^ 10) ^ 7 := by norm_num
  linarith

/-- An element of a residue class in `(0, g]` after a change of sign. -/
lemma neg_rep (x : ℤ) {g : ℕ} (g0 : 0 < g) : ∃ (k : ℤ) (p : ℕ), 0 < p ∧ p ≤ g ∧ x + g * k = -(p : ℤ) := by
  have gz : (0 : ℤ) < g := by exact_mod_cast g0
  have r0 := Int.emod_nonneg (-x) gz.ne'
  have r1 := Int.emod_lt_of_pos (-x) gz
  have dv := Int.emod_add_mul_ediv (-x) g
  by_cases h0 : (-x) % g = 0
  · refine ⟨(-x) / g - 1, g, g0, le_rfl, ?_⟩
    rw [mul_sub, mul_one]; linarith
  · refine ⟨(-x) / g, ((-x) % g).toNat, by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg r0]; linarith

/-- An element of a residue class with the least absolute value. -/
lemma mid_rep (x : ℤ) {g : ℕ} (g0 : 0 < g) : ∃ k z : ℤ, 2 * |z| ≤ g ∧ x + g * k = z := by
  have gz : (0 : ℤ) < g := by exact_mod_cast g0
  have r0 := Int.emod_nonneg x gz.ne'
  have r1 := Int.emod_lt_of_pos x gz
  have dv := Int.emod_add_mul_ediv x g
  by_cases h0 : 2 * (x % g) ≤ g
  · exact ⟨-(x / g), x % g, by rw [abs_of_nonneg r0]; exact h0, by rw [mul_neg]; linarith⟩
  · refine ⟨-(x / g) - 1, x % g - g, by rw [abs_of_nonpos (by linarith)]; linarith, ?_⟩
    rw [mul_sub, mul_neg, mul_one]; linarith

/-- `x` or `-x` is a pair value of a mixed chain, or `-x` is a pure value. -/
def Val {G : Type*} [Group G] (a b c : G) (x : ℕ) : Prop :=
  Mixed a b c x ∨ Mixed a b c (-x) ∨ Dense.Pure a b c (-x)

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The relation of a mixed chain. -/
lemma mixedWith_of_tc (H : Pts a b c D) {p y : ℕ} (h : TC a b c p p y false true true) :
    MixedWith a b c p y := by
  have h1 := h.rel
  have e : (b * a)⁻¹ = a * b := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2]
  unfold MixedWith
  rw [zpow_natCast, zpow_natCast, e]
  simp only [W, Bool.false_eq_true, ite_false, ite_true] at h1
  rw [← h1]; simp only [mul_assoc]

/-- `0` is not a mixed value. -/
lemma not_mixed_zero {r s u w : G} (H : Sys a b r s u w) (hr : orderOf r ≠ 1) (y : ℤ) :
    r ^ (0 : ℤ) * s ^ (0 : ℤ) * (r ^ y * w) ≠ 1 := by
  intro hy
  have e1 : r ^ y * w = 1 := by simpa using hy
  have e2 := H.rw_ y
  rw [e1] at e2
  have e3 : r ^ y = s ^ y := by
    rw [eq_inv_of_mul_eq_one_left e1]; exact (eq_inv_of_mul_eq_one_right e2.symm).symm
  have e4 := H.dis _ _ e3
  rw [e4, one_mul] at e1
  have h1 := H.rw_ 1
  rw [e1, one_mul, mul_one] at h1
  have e5 := H.dis 1 1 h1
  rw [zpow_one] at e5
  exact hr (by rw [e5, orderOf_one])

/-- A mixed chain is given by its signs and its third turn. -/
lemma tc_inj (H : Pts a b c D) (S : Sys a b (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
    ((b * a) * (c * b) * (b * a)⁻¹) (b * a)) {p q y : ℕ} {δ : Bool} (h : TC a b c p p y (!δ) δ δ)
    (h' : TC a b c q q y (!δ) δ δ) : p = q := by
  have key : ∀ {p q y : ℕ}, TC a b c p p y false true true → TC a b c q q y false true true →
      p = q := by
    intro p q y h h'
    have h1 := (S.mixed_iff _ _).1 (mixedWith_of_tc H h)
    have h2 := (S.mixed_iff _ _).1 (mixedWith_of_tc H h')
    have h3 := S.inj_y (d := (q : ℤ) - p) h1 (by rw [add_sub_cancel]; exact h2)
      (by rw [sub_self, zpow_zero])
    rw [zpow_sub, mul_inv_eq_one, zpow_natCast, zpow_natCast] at h3
    exact (pow_injOn_Iio_orderOf h'.p1 h.p1 h3).symm
  cases δ
  · have h1 := h.p1
    have h2 := h'.p1
    have := key (by simpa using (h.rev H).rot) (by simpa using (h'.rev H).rot)
    omega
  · exact key h h'

/-- There are at most `x` mixed chains with given signs and a third turn below `x`. -/
lemma card_VS_le (H : Pts a b c D) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) (δ : Bool)
    (x : ℕ) : (VS a b c δ x).card ≤ x := by
  have S := sys_of H.a2 H.b2 H.c2 h3 hF
  have ex : ∀ p ∈ VS a b c δ x, ∃ y, y < x ∧ TC a b c p p y (!δ) δ δ := fun p hp => (mem_filter.1 hp).2
  choose! Y hY using ex
  calc _ ≤ (range x).card := card_le_card_of_injOn Y (fun p hp => mem_coe.2 (mem_range.2 (hY p hp).1))
        fun p hp q hq h => tc_inj H S (hY p hp).2 (by rw [h]; exact (hY q hq).2)
    _ = x := card_range x

/-- **Few short values.** `m = |bc|` is odd and at least `3.7 · 10¹¹`, `0 < 2x ≤ m`, and `Val y` is false for
`0 < y < x`. Then `1974 |US x| + 668 |VS δ x| + 1000000 ≤ m`. -/
theorem few_short (H : Pts a b c D) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hodd : Odd (orderOf (c * b))) (hm : 37 * 10 ^ 10 ≤ orderOf (c * b)) {x : ℕ} (x0 : 0 < x)
    (hx : 2 * x ≤ orderOf (c * b)) (hv : ∀ y, 0 < y → y < x → ¬ Val a b c y) (δ : Bool) :
    1974 * (US a b c x).card + 668 * (VS a b c δ x).card + 1000000 ≤ orderOf (c * b) := by
  have S := sys_of H.a2 H.b2 H.c2 h3 hF
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  have m0 : 0 < m := em ▸ hodd.pos
  have : NeZero m := ⟨m0.ne'⟩
  -- the pure values
  have hU : ((US a b c x).card : ℝ) ≤ 1 + √((2 * m : ℕ) : ℝ) * hs m := by
    obtain ⟨W, W0, hW, hg⟩ := exists_width (B := x) (em ▸ hodd) x0 (by omega)
    refine pure_interval S em W0 hW _ (fun p hp => mem_range.1 (mem_filter.1 hp).1)
      (fun p hp => (S.pure_iff _).1 (pure_of_ttt H (mem_filter.1 hp).2)) fun g gm gW z => ?_
    obtain ⟨k, p, p0, pg, hk⟩ := neg_rep z (Nat.pos_of_dvd_of_pos gm m0)
    refine ⟨k, fun h => ?_⟩
    rw [hk] at h
    exact hv p p0 (by have := hg g gm gW; omega) (Or.inr (Or.inr ((S.pure_iff _).2 h)))
  -- the mixed values
  have hV : ((VS a b c δ x).card : ℝ) ^ 3 ≤ m * (VS a b c δ x).card + m ^ 2 * fs m := by
    obtain ⟨W, W0, hW, hg⟩ := exists_width (B := 2 * x) (em ▸ hodd) (by omega) (by omega)
    obtain ⟨τ, lo, inj, hτ⟩ : ∃ (τ : ℕ → ℕ) (lo : ℤ), (∀ p ∈ VS a b c δ x, ∀ q ∈ VS a b c δ x,
        τ p = τ q → p = q) ∧ ∀ p ∈ VS a b c δ x, τ p < m ∧ ∃ y : ℤ, lo ≤ y ∧ y < lo + x ∧
          MixedWith a b c (τ p) y := by
      cases δ
      · refine ⟨fun p => m - p, m - x, fun p hp q hq h => ?_, fun p hp => ?_⟩
        · obtain ⟨_, -, h1⟩ := (mem_filter.1 hp).2
          obtain ⟨_, -, h2⟩ := (mem_filter.1 hq).2
          have := h1.p1
          have := h2.p1
          simp only at h; omega
        · obtain ⟨y, hy, h1⟩ := (mem_filter.1 hp).2
          have := h1.p0
          have := h1.s0
          have := h1.s1
          have h2 := mixedWith_of_tc H (by simpa using (h1.rev H).rot)
          rw [em] at h2
          exact ⟨by show m - p < m; omega, _, by omega, by omega, h2⟩
      · refine ⟨id, 0, fun p _ q _ h => h, fun p hp => ?_⟩
        obtain ⟨h0, y, hy, h1⟩ := mem_filter.1 hp
        exact ⟨by rw [← em]; exact mem_range.1 h0, y, by omega, by omega, mixedWith_of_tc H h1⟩
    obtain ⟨A, hA⟩ : ∃ A : Finset (ZMod m), A = (VS a b c δ x).image fun p => ((τ p : ℕ) : ZMod m) :=
      ⟨_, rfl⟩
    have cA : A.card = (VS a b c δ x).card := by
      rw [hA]
      refine card_image_of_injOn fun p hp q hq h => inj p hp q hq ?_
      have h := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hτ p hp).1, ZMod.val_cast_of_lt (hτ q hq).1] at h
    have ex : ∀ z ∈ A, ∃ y : ℤ, lo ≤ y ∧ y < lo + x ∧ MixedWith a b c (z.val : ℤ) y := by
      intro z hz
      rw [hA] at hz
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      rw [ZMod.val_cast_of_lt (hτ p hp).1]
      exact (hτ p hp).2
    choose! Y hY using ex
    rw [← cA]
    refine mixed_interval S em W0 hW A Y (fun z hz => (S.mixed_iff _ _).1 (hY z hz).2.2)
      (fun z hz z' hz' => ?_) fun g gm gW z => ?_
    · obtain ⟨h1, h2, -⟩ := hY z hz
      obtain ⟨h4, h5, -⟩ := hY z' hz'
      rw [abs_lt]; constructor <;> omega
    · obtain ⟨k, t, ht, hk⟩ := mid_rep z (Nat.pos_of_dvd_of_pos gm m0)
      refine ⟨k, fun y h => ?_⟩
      rw [hk] at h
      have t0 : t ≠ 0 := by
        rintro rfl
        exact not_mixed_zero S (by omega) y h
      have h6 : Mixed a b c t := ⟨y, (S.mixed_iff _ _).2 h⟩
      have h7 := hg g gm gW
      rw [Int.abs_eq_natAbs] at ht
      refine hv t.natAbs (Int.natAbs_pos.2 t0) (by omega) ?_
      rcases Int.natAbs_eq t with h | h
      · left; rwa [← h]
      · right; left; rwa [← h]
  rw [em] at hodd hm ⊢
  have h1 := pure_small hodd hm hU
  have h2 := mixed_small hodd hm hV
  have h4 : (1974 * (US a b c x).card + 668 * (VS a b c δ x).card + 1000000 : ℝ) ≤ m := by linarith
  exact_mod_cast h4

end MixedLow
