import NoShort.LoopTri

/-! The distance from the loop.

`nv` is the vector orthogonal to the plane of the loop `(abac)ⁿ`, and `fa g` is the absolute value of the
first coordinate of `g⁻¹ nv`. In the hyperbolic plane this measures the distance of the point `gD` from the
axis of `abac`. It is constant along the loop up to the exchange of `D` and `aD`. Each point has a neighbour
that is farther away (`grow`), and the neighbours of the loop that are not on the loop are at least as far
away as the loop (`far_x`, `far_y`). -/

open Real

namespace SmallOrders

open NoShort

section
variable {m l : ℕ} (d : Data m l) (hm : 5 ≤ m) (hl : 4 ≤ l)

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l
local notation "τ" => tau m l
local notation "DT" => Subgroup.closure {tb m l, tc m l}

/-- The vector orthogonal to the roots of `c` and `aba`. -/
def nv : W := (d.x - d.S, d.n₀, 0)

/-- The distance from the loop. -/
noncomputable def fa (g : Tri m l) : ℝ := |hw d hm hl (nv d) g|

lemma nv_c : rl d (by omega) hl c' (nv d) = nv d := by
  rw [rl_c]; simp [R, B, nv, Data.nc]
lemma nv_A : rl d (by omega) hl (a' * b' * a') (nv d) = nv d := by
  rw [rl_A]
  have : B (nv d) (be d) = 0 := by simp [B, nv, be, Data.na, Data.nb]; ring
  rw [R, this]; simp

lemma nv_tau (n : ℤ) : rl d (by omega) hl (τ ^ n) (nv d) = nv d := by
  have h1 : rl d (by omega) hl τ (nv d) = nv d := by
    rw [tau, map_mul, Module.End.mul_apply, nv_c d hm hl, nv_A d hm hl]
  have h2 : rl d (by omega) hl τ⁻¹ (nv d) = nv d := by
    conv_lhs => rw [← h1]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, map_mul, Module.End.mul_apply, h1, ih]
  | pred n ih => rw [zpow_sub_one, map_mul, Module.End.mul_apply, h2, ih]

lemma fa_tau (n : ℤ) (g : Tri m l) : fa d hm hl (τ ^ n * g) = fa d hm hl g := by
  rw [fa, hw_left, ← zpow_neg, nv_tau d hm hl, fa]
lemma fa_c (g : Tri m l) : fa d hm hl (c' * g) = fa d hm hl g := by
  rw [fa, hw_left, c_inv, nv_c d hm hl, fa]
lemma fa_A (g : Tri m l) : fa d hm hl (a' * b' * a' * g) = fa d hm hl g := by
  have : (a' * b' * a')⁻¹ = a' * b' * a' := by
    simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left ta2, inv_eq_of_mul_eq_one_left tb2, mul_assoc]
  rw [fa, hw_left, this, nv_A d hm hl, fa]
lemma fa_SP {z z' : Tri m l} (h : SP z z') : fa d hm hl z = fa d hm hl z' := by
  rw [fa, hw_SP d hm hl _ h, fa]

/-! ### Numbers -/

/-- `sin (kπ/m)` -/
noncomputable def su (m k : ℕ) : ℝ := sin (k * (π / m))

include hm in
lemma su_ge {k : ℕ} (h1 : 1 ≤ k) (h2 : k + 1 ≤ m) : d.S ≤ su m k := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp := pi_pos
  have key : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ m → d.S ≤ su m k := by
    intro k h1 h2
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (2 : ℝ) * k ≤ m := by exact_mod_cast h2
    have h3 : 0 < π / m := by positivity
    have h4 : (m : ℝ) * (π / m) = π := by field_simp
    rw [d.hS, su]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
  by_cases h : 2 * k ≤ m
  · exact key k h1 h
  · have h3 := key (m - k) (by omega) (by omega)
    have h4 : su m (m - k) = su m k := by
      rw [su, su, Nat.cast_sub (by omega), ← sin_pi_sub]
      congr 1; field_simp; ring
    rwa [h4] at h3

include hl in
lemma q_ge : 1 / 2 ≤ d.q := by
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  rw [d.hq, ← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith))

include hm in
lemma zeta_pow (k : ℕ) : (d.ζ ^ k).re = 1 - 2 * su m k ^ 2 ∧
    (d.ζ ^ k).im = 2 * su m k * cos (k * (π / m)) := by
  have h1 : d.ζ ^ k = Complex.exp (((2 * (k * (π / m)) : ℝ) : ℂ) * Complex.I) := by
    rw [d.ζ_eq (by omega), ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_two_mul, sin_two_mul, su]
  exact ⟨by linear_combination 2 * sin_sq_add_cos_sq (k * (π / m)), rfl⟩

lemma su_pred (k : ℕ) : su m (k + 1) * d.C - cos ((k + 1 : ℕ) * (π / m)) * d.S = su m k := by
  rw [su, su, d.hC, d.hS, ← sin_sub]; congr 1; push_cast; ring

/-- the value of `fa` at `a` -/
def fy : ℝ := 2 * d.S * d.n₀ ^ 2 - (d.x - d.S)

lemma nS : d.S * (d.S * d.n₀ ^ 2) = d.q ^ 2 + d.q * d.C + d.C ^ 2 - 3 / 4 := by
  have h1 := d.hn; have h2 := d.hx; have h3 := d.hSC
  linear_combination d.S ^ 2 * h1 + (d.x * d.S + 1 / 2 + d.q * d.C) * h2 + (d.q ^ 2 - 1) * h3

include hl in
lemma x_le_fy : d.x - d.S ≤ fy d := by
  have h1 := nS d; have h2 := d.hx; have h3 := d.hSC; have h4 := q_ge d hl
  have h5 : 0 ≤ d.S * (d.S * d.n₀ ^ 2 - (d.x - d.S)) := by
    have : d.S * (d.S * d.n₀ ^ 2 - (d.x - d.S)) = d.q ^ 2 - 1 / 4 := by
      linear_combination h1 - h2 + h3
    rw [this]; nlinarith
  have h6 := nonneg_of_mul_nonneg_right h5 d.S0
  unfold fy; linarith

lemma R_na_1 (z : W) : (R d.na z).1 = z.1 + 2 * d.n₀ * (z.1 * d.n₀ - (z.2.1 * d.x + z.2.2 * d.q)) := by
  simp only [R, B, Data.na, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring

/-- the value at `g δ a` for the rotation `δ = (bc)⁻ⁱ` -/
lemma hw_rot (w : W) (g : Tri m l) (i : ℕ) :
    hw d hm hl w (g * ((b' * c') ^ i)⁻¹ * a') =
      (rl d (by omega) hl g⁻¹ w).1 + 2 * d.n₀ * ((rl d (by omega) hl g⁻¹ w).1 * d.n₀ -
        ((d.ζ ^ i * Data.u (rl d (by omega) hl g⁻¹ w)).re * d.x +
          (d.ζ ^ i * Data.u (rl d (by omega) hl g⁻¹ w)).im * d.q)) := by
  have hm3 : 3 ≤ m := by omega
  rw [hw_s d hm hl w _ _ ta2, rl_a, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply, R_na_1]
  obtain ⟨h1, h2⟩ := rho_bc d hm3 hl i (rl d hm3 hl g⁻¹ w)
  rw [← rl_apply] at h1 h2
  rw [h2, ← h1]; rfl

/-! ### A neighbour that is farther away -/

lemma grow (g : Tri m l) : ∃ δ ∈ DT, fa d hm hl g < fa d hm hl (g * δ * a') := by
  have hm3 : 3 ≤ m := by omega
  by_contra hc
  push Not at hc
  set v := rl d hm3 hl g⁻¹ (nv d) with hv
  have h1 : ∀ i : ℕ, |v.1 + 2 * d.n₀ * (v.1 * d.n₀ - ((d.ζ ^ i * Data.u v).re * d.x +
      (d.ζ ^ i * Data.u v).im * d.q))| ≤ |v.1| := fun i => by
    have := hc ((b' * c') ^ i)⁻¹ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ bD cD) i))
    rw [fa, fa, hw_rot] at this
    exact this
  have hn := d.n0
  -- the sum over all rotations
  have h2 : v.1 = 0 := by
    have hz : ∑ i ∈ Finset.range m, d.ζ ^ i = 0 := (d.ζ_prim hm3).geom_sum_eq_zero (by omega)
    have h3 : ∑ i ∈ Finset.range m, (v.1 + 2 * d.n₀ * (v.1 * d.n₀ - ((d.ζ ^ i * Data.u v).re * d.x +
      (d.ζ ^ i * Data.u v).im * d.q))) = m * (v.1 * (1 + 2 * d.n₀ ^ 2)) := by
      have h4 : ∑ i ∈ Finset.range m, d.ζ ^ i * Data.u v = 0 := by rw [← Finset.sum_mul, hz, zero_mul]
      have h5 := congrArg Complex.re h4
      have h6 := congrArg Complex.im h4
      rw [Complex.re_sum, Complex.zero_re] at h5
      rw [Complex.im_sum, Complex.zero_im] at h6
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul (f := fun i => (d.ζ ^ i * Data.u v).re),
        ← Finset.sum_mul (f := fun i => (d.ζ ^ i * Data.u v).im), h5, h6]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h4 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) => h1 i)
    rw [h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_pos (show 0 < 1 + 2 * d.n₀ ^ 2 by positivity)] at h4
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h5 := le_of_mul_le_mul_left h4 hm0
    have h6 : |v.1| * d.n₀ ^ 2 ≤ 0 := by linarith
    have h7 : |v.1| ≤ 0 := by
      by_contra h8; push Not at h8
      have := mul_pos h8 (pow_pos hn 2)
      linarith
    exact abs_nonpos_iff.1 h7
  have h3 : ∀ i : ℕ, (d.ζ ^ i * Data.u v).re * d.x + (d.ζ ^ i * Data.u v).im * d.q = 0 := fun i => by
    have := h1 i
    rw [h2] at this
    simp only [zero_mul, zero_add, zero_sub, abs_zero] at this
    have h4 := abs_nonpos_iff.1 this
    have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith
  have e0 := h3 0
  have e1 := h3 1
  have hS := d.S0; have hC := d.C0; have hx := d.x0
  simp only [pow_zero, one_mul, pow_one, Complex.mul_re, Complex.mul_im, Data.u, Data.ζ] at e0 e1
  have e2 : (2 * d.S * d.C) * (v.2.1 * d.q - v.2.2 * d.x) = 0 := by
    linear_combination e1 - (d.C ^ 2 - d.S ^ 2) * e0
  have e3 := (mul_eq_zero.1 e2).resolve_left (by positivity)
  have hp : (0 : ℝ) < d.x ^ 2 + d.q ^ 2 := by positivity
  have p0 : v.2.1 = 0 := by
    have : v.2.1 * (d.x ^ 2 + d.q ^ 2) = 0 := by linear_combination d.x * e0 + d.q * e3
    exact (mul_eq_zero.1 this).resolve_right hp.ne'
  have r0 : v.2.2 = 0 := by
    rw [p0] at e0
    have : v.2.2 * d.q = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d.q0.ne'
  have h4 : B v v = B (nv d) (nv d) := rl_B d hm3 hl _ _ _
  have h5 : B v v = 0 := by simp [B, h2, p0, r0]
  have h6 : B (nv d) (nv d) = 2 * d.q * d.C + d.q ^ 2 + d.C ^ 2 - 1 := by
    simp only [B, nv]; linear_combination d.hn + 2 * d.hx - d.hSC
  have h7 : 1 < d.C + d.q := ka_gt d hm3
  nlinarith

/-! ### The neighbours of the loop -/

/-- The point `gD` is on the loop. -/
def On (g : Tri m l) : Prop := ∃ n : ℤ, ∃ s : Tri m l, (s = 1 ∨ s = a') ∧ SP g (τ ^ n * s)

lemma On.c {g : Tri m l} (h : On g) : On (c' * g) := by
  obtain ⟨n, s, rfl | rfl, h⟩ := h
  · refine ⟨-n, 1, Or.inl rfl, (h.left c').trans ?_⟩
    rw [mul_one, mul_one]; exact c_x n
  · exact ⟨-n - 1, a', Or.inr rfl, (h.left c').trans (c_y n)⟩
lemma On.tau {g : Tri m l} (h : On g) (k : ℤ) : On (τ ^ k * g) := by
  obtain ⟨n, s, hs, h⟩ := h
  refine ⟨k + n, s, hs, ?_⟩
  have := h.left (τ ^ k)
  rwa [← mul_assoc, ← zpow_add] at this
lemma On.A {g : Tri m l} (h : On g) : On (a' * b' * a' * g) := by
  have := h.c.tau 1
  rw [zpow_one, ← mul_assoc] at this
  convert this using 2
  simp only [NoShort.tau, mul_assoc, tc2, mul_one]

lemma fa_one : fa d hm hl 1 = d.x - d.S := by
  rw [fa, hw, inv_one, map_one]; exact abs_of_pos (xS d hm)

lemma nv_a : rl d (by omega) hl a' (nv d) =
    (-fy d, -(2 * d.n₀ * d.q * d.C), -(2 * d.n₀ * d.q * d.S)) := by
  have h2 := d.hx
  have h1 : B (nv d) d.na = d.S * d.n₀ := by simp only [B, nv, Data.na]; ring
  rw [rl_a, R, h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [nv, Data.na, fy, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [nv, Data.na, Prod.snd_sub, Prod.smul_snd, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    linear_combination (-2 * d.n₀) * h2
  · simp only [nv, Data.na, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring

lemma fa_a : fa d hm hl a' = fy d := by
  rw [fa, hw, inv_eq_of_mul_eq_one_left ta2, nv_a d hm hl, abs_neg]
  exact abs_of_nonneg ((xS d hm).le.trans (x_le_fy d hl))

lemma rot_x {i : ℕ} (h1 : 2 ≤ i) (h2 : i + 1 ≤ m) : fy d ≤ fa d hm hl (((b' * c') ^ i)⁻¹ * a') := by
  have h3 := hw_rot d hm hl (nv d) 1 i
  rw [one_mul, inv_one, map_one, Module.End.one_apply] at h3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  obtain ⟨z1, z2⟩ := zeta_pow d hm (j + 1)
  have s1 := su_ge d hm (k := j + 1) (by omega) h2
  have s2 := su_ge d hm (k := j) (by omega) (by omega)
  have s3 := su_pred d j
  have hS := d.S0; have hq := q_ge d hl; have hx := d.hx; have hn := d.n0
  have e1 : (nv d).1 = d.x - d.S := rfl
  have e2 : (nv d).2.1 = d.n₀ := rfl
  have e3 : (nv d).2.2 = 0 := rfl
  simp only [Complex.mul_re, Complex.mul_im, Data.u, e1, e2, e3, z1, z2] at h3
  rw [fa, h3]
  set u := su m (j + 1)
  set w := cos ((j + 1 : ℕ) * (π / m))
  set u' := su m j
  refine le_trans ?_ (le_abs_self _)
  have key : d.S ≤ -d.S + 2 * u * (d.x * u - d.q * w) := by
    have e : d.S * (u * (d.x * u - d.q * w)) = u * (u / 2 + d.q * u') := by
      rw [← s3]; linear_combination u ^ 2 * hx
    have e2 : d.S * d.S ≤ u * (u / 2 + d.q * u') := by
      have : d.S ≤ u / 2 + d.q * u' := by nlinarith
      exact mul_le_mul s1 this hS.le (hS.le.trans s1)
    rw [← e] at e2
    linarith [le_of_mul_le_mul_left e2 hS]
  have key2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * d.n₀ ^ 2 by positivity)
  have hxs := xS d hm
  unfold fy
  linarith

lemma far_x {δ : Tri m l} (hδ : δ ∈ DT) (h : ¬ On (δ * a')) : fy d ≤ fa d hm hl (δ * a') := by
  have key : ∀ i < m, ¬ On (((b' * c') ^ i)⁻¹ * a') → fy d ≤ fa d hm hl (((b' * c') ^ i)⁻¹ * a') := by
    intro i hi h
    refine rot_x d hm hl ?_ (by omega)
    by_contra h2
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h ⟨0, a', Or.inr rfl, by simpa using SP.refl _⟩
    · apply h
      have h3 : On (c' * (b' * a')) := by
        refine On.c ⟨1, 1, Or.inl rfl, ?_⟩
        have := (tau_next (m := m) (l := l) 1).symm
        simpa using this
      convert h3 using 1
      rw [pow_one, mul_inv_rev, c_inv, inv_eq_of_mul_eq_one_left tb2, mul_assoc]
  obtain ⟨i, hi, h1 | h1⟩ := (mem_dih tb2 tc2 (by omega) tbc).1 (Subgroup.inv_mem _ hδ)
  · rw [← inv_inv δ, h1] at h ⊢
    exact key i hi h
  · rw [← inv_inv δ, h1, mul_inv_rev, c_inv, mul_assoc] at h ⊢
    rw [fa_c]
    exact key i hi fun h2 => h h2.c

lemma rot_y {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ m) : fy d ≤ fa d hm hl (a' * ((b' * c') ^ i)⁻¹ * a') := by
  have h3 := hw_rot d hm hl (nv d) a' i
  rw [inv_eq_of_mul_eq_one_left ta2, nv_a d hm hl] at h3
  obtain ⟨z1, z2⟩ := zeta_pow d hm i
  have s1 := su_ge d hm (k := i) h1 h2
  have s2 : 0 ≤ su m (i + 1) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h4 : (((i + 1 : ℕ)) : ℝ) ≤ m := by exact_mod_cast h2
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    calc _ ≤ (m : ℝ) * (π / m) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = π := by field_simp
  have hS := d.S0; have hq := q_ge d hl; have hx := d.hx; have hn := d.n0; have hSC := d.hSC
  have s3 : su m (i + 1) = su m i * d.C + cos (i * (π / m)) * d.S := by
    rw [su, su, d.hC, d.hS, ← sin_add]; congr 1; push_cast; ring
  have tr : su m i ^ 2 + cos (i * (π / m)) ^ 2 = 1 := sin_sq_add_cos_sq _
  simp only [Complex.mul_re, Complex.mul_im, Data.u, z1, z2] at h3
  rw [fa, h3]
  set u := su m i
  set w := cos (i * (π / m))
  set u' := su m (i + 1)
  rw [← abs_neg]
  refine le_trans ?_ (le_abs_self _)
  -- the bracket
  have key : d.S ≤ 4 * d.q * u * (d.x * u' - d.q * (w * d.C - u * d.S)) := by
    have e : d.S * (u * (d.x * u' - d.q * (w * d.C - u * d.S))) = u * (u' / 2 + d.q * u) := by
      rw [s3]; linear_combination u * (u * d.C + w * d.S) * hx + d.q * u ^ 2 * hSC
    have e2 : d.S * d.S ≤ 4 * d.q * (u * (u' / 2 + d.q * u)) := by
      have hu : 0 < u := hS.trans_le s1
      have a1 : d.S * d.S ≤ u * u := mul_le_mul s1 s1 hS.le hu.le
      have a2 : 0 ≤ d.q * (u * u') := mul_nonneg (by linarith) (mul_nonneg hu.le s2)
      have a3 : 1 ≤ 4 * d.q ^ 2 := by nlinarith
      nlinarith [mul_pos hu hu]
    rw [← e] at e2
    have : d.S * d.S ≤ d.S * (4 * d.q * u * (d.x * u' - d.q * (w * d.C - u * d.S))) := by linarith
    exact le_of_mul_le_mul_left this hS
  have key2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * d.n₀ ^ 2 by positivity)
  have hf : fy d = -d.S + 2 * d.q * (d.x * d.C + d.q * d.S) := by
    unfold fy; linear_combination 2 * d.S * d.hn + 2 * d.x * hx
  have e : 2 * d.n₀ * (-fy d * d.n₀ -
      (((1 - 2 * u ^ 2) * -(2 * d.n₀ * d.q * d.C) - 2 * u * w * -(2 * d.n₀ * d.q * d.S)) * d.x +
        ((1 - 2 * u ^ 2) * -(2 * d.n₀ * d.q * d.S) + 2 * u * w * -(2 * d.n₀ * d.q * d.C)) * d.q)) =
      2 * d.n₀ ^ 2 * (d.S - 4 * d.q * u * (d.x * u' - d.q * (w * d.C - u * d.S))) := by
    rw [hf, s3]; ring
  rw [e]
  linarith

lemma far_y {δ : Tri m l} (hδ : δ ∈ DT) (h : ¬ On (a' * δ * a')) : fy d ≤ fa d hm hl (a' * δ * a') := by
  have key : ∀ i < m, ¬ On (a' * ((b' * c') ^ i)⁻¹ * a') → fy d ≤ fa d hm hl (a' * ((b' * c') ^ i)⁻¹ * a') := by
    intro i hi h
    refine rot_y d hm hl ?_ (by omega)
    by_contra h2
    obtain rfl : i = 0 := by omega
    exact h ⟨0, 1, Or.inl rfl, by simpa [ta2] using SP.refl _⟩
  obtain ⟨i, hi, h1 | h1⟩ := (mem_dih tb2 tc2 (by omega) tbc).1 (Subgroup.inv_mem _ hδ)
  · rw [← inv_inv δ, h1] at h ⊢
    exact key i hi h
  · obtain ⟨j, hj, h2⟩ : ∃ j < m, δ = b' * ((b' * c') ^ j)⁻¹ := by
      have e : δ = c' * ((b' * c') ^ i)⁻¹ := by rw [← inv_inv δ, h1, mul_inv_rev, c_inv]
      have e2 : c' = b' * (b' * c') := by rw [← mul_assoc, tb2, one_mul]
      rcases i with _ | i
      · refine ⟨m - 1, by omega, ?_⟩
        have h3 : (b' * c') ^ (m - 1) * (b' * c') = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]; exact tbc
        rw [e, pow_zero, inv_one, mul_one, inv_eq_of_mul_eq_one_right h3, ← mul_assoc, tb2, one_mul]
      · refine ⟨i, by omega, ?_⟩
        rw [e]; nth_rewrite 1 [e2]
        rw [pow_succ, mul_inv_rev, mul_assoc b', mul_inv_cancel_left]
    have e : a' * δ * a' = a' * b' * a' * (a' * ((b' * c') ^ j)⁻¹ * a') := by
      rw [h2]; simp only [mul_assoc]; rw [← mul_assoc a' a', ta2, one_mul]
    rw [e] at h ⊢
    rw [fa_A]
    exact key j hj fun h3 => h h3.A

/-- A neighbour of the loop is on the loop or at least as far as each point of the loop. -/
lemma far {s δ : Tri m l} (hs : s = 1 ∨ s = a') (hδ : δ ∈ DT) (h : ¬ On (s * δ * a')) {g : Tri m l}
    (hg : On g) : fa d hm hl g ≤ fa d hm hl (s * δ * a') := by
  have h1 : fa d hm hl g ≤ fy d := by
    obtain ⟨n, s, rfl | rfl, h⟩ := hg
    · rw [fa_SP d hm hl h, fa_tau, fa_one]; exact x_le_fy d hl
    · rw [fa_SP d hm hl h, fa_tau, fa_a]
  refine h1.trans ?_
  rcases hs with rfl | rfl
  · rw [one_mul] at h ⊢; exact far_x d hm hl hδ h
  · exact far_y d hm hl hδ h

end
end SmallOrders
