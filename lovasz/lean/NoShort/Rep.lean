import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.GroupTheory.PresentedGroup

/-! The triangle group `Δ(3, m, l)` as a group of transformations of a real space of dimension 3.

This replaces the hyperbolic tiling of `lovasz/EVEN.md`, section 5. All that is used of the geometry
is one number `ht g` for each element `g` of the group: the first coordinate of `g⁻¹ ξ` for a fixed
vector `ξ`. It does not change under `b` and `c`, and among the `m` elements `g (bc)ⁱ a` at most one
has `ht` at most `ht g` (`near`). -/

open Real

namespace NoShort

/-! ### The space and its reflections -/

/-- The space. -/
abbrev W := ℝ × ℝ × ℝ

/-- The form `- h h' + s s' + t t'`. -/
def B (v w : W) : ℝ := - v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

/-- Reflection in a vector `n` with `B n n = 1`. -/
def R (n w : W) : W := w - (2 * B w n) • n

lemma B_sub (v w u : W) : B (v - w) u = B v u - B w u := by simp [B]; ring
lemma B_smul (r : ℝ) (w u : W) : B (r • w) u = r * B w u := by simp [B]; ring
lemma B_symm (v w : W) : B v w = B w v := by simp [B]; ring

lemma R_R {n : W} (hn : B n n = 1) (w : W) : R n (R n w) = w := by
  simp only [R, B_sub, B_smul, hn]
  module

lemma R_braid {n n' : W} (hn : B n n = 1) (hn' : B n' n' = 1) (h : B n n' = -1 / 2) (w : W) :
    R n (R n' (R n w)) = R n' (R n (R n' w)) := by
  have h' : B n' n = -1 / 2 := by rw [B_symm, h]
  simp only [R, B_sub, B_smul, hn, hn', h, h']
  module

lemma B_R {n : W} (hn : B n n = 1) (w u : W) : B (R n w) (R n u) = B w u := by
  simp only [R, B_sub, B_smul]
  rw [B_symm w, B_symm n (u - _), B_sub, B_smul, B_sub, B_smul, hn, B_symm u w, B_symm u n,
    B_symm n w]
  ring

/-- Reflection of the complex plane in the line orthogonal to a unit vector. -/
lemma refl_plane {N : ℂ} (hN : N.re ^ 2 + N.im ^ 2 = 1) (z : ℂ) :
    z - (2 * (z.re * N.re + z.im * N.im) : ℝ) * N = - N ^ 2 * (starRingEnd ℂ) z := by
  apply Complex.ext
  · simp [pow_two]
    linear_combination (-z.re) * hN
  · simp [pow_two]
    linear_combination (-z.im) * hN

/-! ### The numbers -/

/-- The numbers that describe the triangle: `C`, `S` are cosine and sine of `π / m`, and `q`, `σ`
of `π / l`. -/
structure Data (m l : ℕ) where
  C : ℝ
  S : ℝ
  q : ℝ
  σ : ℝ
  x : ℝ
  n₀ : ℝ
  hC : C = cos (π / m)
  hS : S = sin (π / m)
  hq : q = cos (π / l)
  hσ : σ = sin (π / l)
  hx : x * S = 1 / 2 + q * C
  hn : n₀ ^ 2 = x ^ 2 + q ^ 2 - 1
  C0 : 0 < C
  S0 : 0 < S
  q0 : 0 < q
  σ0 : 0 < σ
  x0 : 0 < x
  n0 : 0 < n₀
  key : C ^ 2 ≤ n₀ ^ 2 * S ^ 2

/-- For `m ≥ 3` and `l ≥ 4` there are such numbers. -/
lemma exists_data {m l : ℕ} (hm : 3 ≤ m) (hl : 4 ≤ l) : Nonempty (Data m l) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have a1 : π / m ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm'
  have a2 : π / l ≤ π / 4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hl'
  have b1 : 0 < π / m := div_pos pi_pos (by linarith)
  have b2 : 0 < π / l := div_pos pi_pos (by linarith)
  have hp := pi_pos
  have c1 : 1 / 2 ≤ cos (π / m) := by
    rw [← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi b1.le (by linarith) a1
  have c2 : √2 / 2 ≤ cos (π / l) := by
    rw [← cos_pi_div_four]; exact cos_le_cos_of_nonneg_of_le_pi b2.le (by linarith) a2
  have s1 : 0 < sin (π / m) := sin_pos_of_pos_of_lt_pi b1 (by linarith)
  have s2 : 0 < sin (π / l) := sin_pos_of_pos_of_lt_pi b2 (by linarith)
  have h2 : (7 / 5 : ℝ) ≤ √2 := by
    rw [show (7 / 5 : ℝ) = √((7 / 5) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  have h2' := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  set C := cos (π / m) with hC
  set S := sin (π / m) with hS
  set q := cos (π / l) with hq
  have hq0 : 0 < q := by linarith
  have hSC : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
  have k1 : 1 / 2 ≤ q ^ 2 := by nlinarith
  have k2 : 7 / 20 ≤ q * C := by nlinarith
  let x := (1 / 2 + q * C) / S
  have hx : x * S = 1 / 2 + q * C := div_mul_cancel₀ _ s1.ne'
  have e : (x ^ 2 + q ^ 2 - 1) * S ^ 2 = 1 / 4 + q * C + q ^ 2 - 1 + C ^ 2 := by
    calc (x ^ 2 + q ^ 2 - 1) * S ^ 2 = (x * S) ^ 2 + (q ^ 2 - 1) * S ^ 2 := by ring
      _ = _ := by rw [hx, show S ^ 2 = 1 - C ^ 2 by linarith]; ring
  have hpos : 0 < x ^ 2 + q ^ 2 - 1 := by
    have : 0 < (x ^ 2 + q ^ 2 - 1) * S ^ 2 := by rw [e]; nlinarith
    exact (pos_iff_pos_of_mul_pos this).2 (by positivity)
  refine ⟨⟨C, S, q, sin (π / l), x, √(x ^ 2 + q ^ 2 - 1), hC, hS, hq, rfl, hx, sq_sqrt hpos.le,
    by linarith, s1, hq0, s2, div_pos (by nlinarith) s1, sqrt_pos.2 hpos, ?_⟩⟩
  rw [sq_sqrt hpos.le, e]; nlinarith

namespace Data
variable {m l : ℕ} (d : Data m l)

/-- The normal vectors of the three reflections. -/
def na : W := (d.n₀, d.x, d.q)
/-- The normal vectors of the three reflections. -/
def nb : W := (0, -d.S, d.C)
/-- The normal vectors of the three reflections. -/
def nc : W := (0, 0, -1)

lemma hSC : d.S ^ 2 + d.C ^ 2 = 1 := by rw [d.hC, d.hS]; exact sin_sq_add_cos_sq _
lemma hqσ : d.σ ^ 2 + d.q ^ 2 = 1 := by rw [d.hq, d.hσ]; exact sin_sq_add_cos_sq _

lemma naa : B d.na d.na = 1 := by simp only [B, na]; linear_combination -d.hn
lemma nbb : B d.nb d.nb = 1 := by simp only [B, nb]; linear_combination d.hSC
lemma ncc : B (nc) (nc) = 1 := by simp [B, nc]
lemma nab : B d.na d.nb = -1 / 2 := by simp only [B, na, nb]; linear_combination -d.hx

/-- The last two coordinates as a complex number. -/
def u (w : W) : ℂ := ⟨w.2.1, w.2.2⟩

/-- `ζ = exp (2πi/m)`. -/
noncomputable def ζ : ℂ := ⟨d.C ^ 2 - d.S ^ 2, 2 * d.S * d.C⟩

lemma ζ_eq (hm : 3 ≤ m) : d.ζ = Complex.exp (2 * π * Complex.I / m) := by
  have : 2 * (π : ℂ) * Complex.I / m = ((2 * (π / m) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, cos_two_mul, ← d.hC]
    simp only [ζ]; linear_combination -d.hSC
  · rw [Complex.exp_ofReal_mul_I_im, sin_two_mul, ← d.hC, ← d.hS]; simp only [ζ]

lemma ζ_prim (hm : 3 ≤ m) : IsPrimitiveRoot d.ζ m := by
  rw [d.ζ_eq hm]; exact Complex.isPrimitiveRoot_exp m (by omega)

lemma u_b (w : W) : u (R d.nb w) = d.ζ * (starRingEnd ℂ) (u w) := by
  have h := refl_plane (N := ⟨-d.S, d.C⟩) (by simpa using d.hSC) (u w)
  have h1 : u (R d.nb w) = u w - (2 * ((u w).re * (-d.S) + (u w).im * d.C) : ℝ) * ⟨-d.S, d.C⟩ := by
    apply Complex.ext <;> simp [u, R, B, nb] <;> ring
  rw [h1, h]
  congr 1
  apply Complex.ext <;> simp [ζ, pow_two] <;> ring

lemma u_c (w : W) : u (R nc w) = (starRingEnd ℂ) (u w) := by
  apply Complex.ext <;> simp [u, R, B, nc]; ring

lemma h_b (w : W) : (R d.nb w).1 = w.1 := by simp [R, nb]
lemma h_c (w : W) : (R nc w).1 = w.1 := by simp [R, nc]

/-- The coordinate in the plane orthogonal to `ξ`. -/
noncomputable def U (w : W) : ℂ := ⟨(-w.1 * d.n₀ + w.2.1 * d.x) / d.σ, w.2.2⟩

/-- The vector fixed by `a` and `c`. -/
def ξ : W := (d.x, d.n₀, 0)

/-- `ω = exp (-2πi/l)`. -/
noncomputable def ω : ℂ := - (⟨d.σ, d.q⟩ : ℂ) ^ 2

lemma ω_inv (hl : 4 ≤ l) : d.ω⁻¹ = Complex.exp (2 * π * Complex.I / l) := by
  have : 2 * (π : ℂ) * Complex.I / l = ((2 * (π / l) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  symm
  apply eq_inv_of_mul_eq_one_left
  have e : Complex.exp (((2 * (π / l) : ℝ) : ℂ) * Complex.I) = ⟨d.q ^ 2 - d.σ ^ 2, 2 * d.σ * d.q⟩ := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, cos_two_mul, ← d.hq]
      simp only; linear_combination d.hqσ
    · rw [Complex.exp_ofReal_mul_I_im, sin_two_mul, ← d.hq, ← d.hσ]
  rw [e]
  have h := d.hqσ
  apply Complex.ext
  · simp [ω, pow_two]
    have : (d.σ ^ 2 + d.q ^ 2) ^ 2 = 1 := by rw [h]; norm_num
    linear_combination this
  · simp [ω, pow_two]; ring

lemma ω_prim (hl : 4 ≤ l) : IsPrimitiveRoot d.ω l := by
  rw [← IsPrimitiveRoot.inv_iff, d.ω_inv hl]; exact Complex.isPrimitiveRoot_exp l (by omega)

lemma hxn : d.x ^ 2 - d.n₀ ^ 2 = d.σ ^ 2 := by linear_combination -d.hn - d.hqσ

lemma U_a (w : W) : d.U (R d.na w) = d.ω * (starRingEnd ℂ) (d.U w) := by
  have hσ := d.σ0.ne'
  have h := refl_plane (N := ⟨d.σ, d.q⟩) (by simpa using d.hqσ) (d.U w)
  have hB : B w d.na = (d.U w).re * d.σ + (d.U w).im * d.q := by
    simp only [B, na, U]; field_simp
  have h1 : d.U (R d.na w) = d.U w - (2 * ((d.U w).re * d.σ + (d.U w).im * d.q) : ℝ) * ⟨d.σ, d.q⟩ := by
    rw [← hB]
    apply Complex.ext
    · simp only [U, R, na, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination (-2 * B w (d.n₀, d.x, d.q)) * d.hxn
    · simp [U, R, na]
  rw [h1, h, ω]

lemma U_c (w : W) : d.U (R nc w) = (starRingEnd ℂ) (d.U w) := by
  apply Complex.ext <;> simp [U, R, B, nc]; ring

lemma ξ_a : R d.na d.ξ = d.ξ := by
  have : B d.ξ d.na = 0 := by simp only [B, ξ, na]; ring
  simp [R, this]
lemma ξ_c : R nc d.ξ = d.ξ := by
  have : B d.ξ nc = 0 := by simp [B, ξ, nc]
  simp [R, this]

lemma ext_u {w w' : W} (h1 : w.1 = w'.1) (h2 : u w = u w') : w = w' := by
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  exact Prod.ext h1 (Prod.ext h3 h4)

lemma ext_U {w w' : W} (h1 : B w d.ξ = B w' d.ξ) (h2 : d.U w = d.U w') : w = w' := by
  have hσ := d.σ0.ne'
  have h3 := congrArg Complex.re h2
  have h4 : w.2.2 = w'.2.2 := congrArg Complex.im h2
  simp only [U] at h3
  field_simp at h3
  simp only [B, ξ] at h1
  have hs : d.σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  refine Prod.ext (mul_right_cancel₀ hs ?_) (Prod.ext (mul_right_cancel₀ hs ?_) h4)
  · rw [← d.hxn]; linear_combination -d.x * h1 + d.n₀ * h3
  · rw [← d.hxn]; linear_combination -d.n₀ * h1 + d.x * h3

/-! ### The permutations -/

/-- The reflection for `a` as a permutation, and so on. -/
def pa : Equiv.Perm W := ⟨R d.na, R d.na, R_R d.naa, R_R d.naa⟩
/-- The reflection for `b`. -/
def pb : Equiv.Perm W := ⟨R d.nb, R d.nb, R_R d.nbb, R_R d.nbb⟩
/-- The reflection for `c`. -/
def pc : Equiv.Perm W := ⟨R nc, R nc, R_R ncc, R_R ncc⟩

lemma pa2 : d.pa * d.pa = 1 := Equiv.ext fun w => R_R d.naa w
lemma pb2 : d.pb * d.pb = 1 := Equiv.ext fun w => R_R d.nbb w
lemma pc2 : pc * pc = 1 := Equiv.ext fun w => R_R ncc w

lemma pab : (d.pa * d.pb) ^ 3 = 1 := by
  have h : d.pa * d.pb * d.pa = d.pb * d.pa * d.pb :=
    Equiv.ext fun w => R_braid d.naa d.nbb d.nab w
  calc (d.pa * d.pb) ^ 3 = (d.pa * d.pb * d.pa) * (d.pb * d.pa * d.pb) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = d.pb * d.pa * (d.pb * d.pb) * d.pa * d.pb := by rw [h]; simp only [mul_assoc]
    _ = d.pb * (d.pa * d.pa) * d.pb := by rw [d.pb2, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [d.pa2, mul_one, d.pb2]

lemma pbc_pow (i : ℕ) (w : W) : ((d.pb * pc) ^ i) w = ((d.pb * pc) ^ i) w ∧
    (((d.pb * pc) ^ i) w).1 = w.1 ∧ u (((d.pb * pc) ^ i) w) = d.ζ ^ i * u w := by
  refine ⟨rfl, ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have e : ∀ w, (d.pb * pc) w = R d.nb (R nc w) := fun _ => rfl
    rw [e]
    refine ⟨by rw [d.h_b, h_c, ih.1], ?_⟩
    rw [d.u_b, u_c, Complex.conj_conj, ih.2, pow_succ']; ring

lemma pbc (hm : 3 ≤ m) : (d.pb * pc) ^ m = 1 := Equiv.ext fun w => by
  obtain ⟨-, h1, h2⟩ := d.pbc_pow m w
  exact ext_u h1 (by rw [h2, (d.ζ_prim hm).pow_eq_one, one_mul]; rfl)

lemma pac_pow (i : ℕ) (w : W) : B (((d.pa * pc) ^ i) w) d.ξ = B w d.ξ ∧
    d.U (((d.pa * pc) ^ i) w) = d.ω ^ i * d.U w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have e : ∀ w, (d.pa * pc) w = R d.na (R nc w) := fun _ => rfl
    rw [e]
    constructor
    · rw [← ih.1]
      conv_lhs => rw [← d.ξ_a, B_R d.naa, ← d.ξ_c, B_R ncc]
    · rw [d.U_a, d.U_c, Complex.conj_conj, ih.2, pow_succ']; ring

lemma pac (hl : 4 ≤ l) : (d.pa * pc) ^ l = 1 := Equiv.ext fun w => by
  obtain ⟨h1, h2⟩ := d.pac_pow l w
  exact d.ext_U h1 (by rw [h2, (d.ω_prim hl).pow_eq_one, one_mul]; rfl)

/-! ### The cone -/

/-- The open cone. -/
def InCone (w : W) : Prop := 0 < w.1 ∧ w.2.1 ^ 2 + w.2.2 ^ 2 < w.1 ^ 2

lemma cone_iff (w : W) : InCone w ↔ 0 < w.1 ∧ B w w < 0 := by
  unfold InCone B
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by nlinarith⟩

lemma cone_ξ : InCone d.ξ := by
  refine ⟨d.x0, ?_⟩
  have := d.hxn
  have := pow_pos d.σ0 2
  simp only [ξ]; nlinarith

lemma cone_a {w : W} (h : InCone w) : InCone (R d.na w) := by
  have h' := (cone_iff w).1 h
  refine (cone_iff _).2 ⟨?_, by rw [B_R d.naa]; exact h'.2⟩
  obtain ⟨h1, h2⟩ := h
  -- first coordinate: `h - 2 t n₀` with `t = ⟨u, n₁⟩ - h n₀`
  have e : (R d.na w).1 = (1 + 2 * d.n₀ ^ 2) * w.1 - 2 * d.n₀ * (w.2.1 * d.x + w.2.2 * d.q) := by
    simp [R, na, B]; ring
  rw [e]
  have h3 : (w.2.1 * d.x + w.2.2 * d.q) ^ 2 ≤ (w.2.1 ^ 2 + w.2.2 ^ 2) * (d.n₀ ^ 2 + 1) := by
    rw [show d.n₀ ^ 2 + 1 = d.x ^ 2 + d.q ^ 2 by linear_combination d.hn]
    nlinarith [sq_nonneg (w.2.1 * d.q - w.2.2 * d.x)]
  have h4 : (2 * d.n₀ * (w.2.1 * d.x + w.2.2 * d.q)) ^ 2 < ((1 + 2 * d.n₀ ^ 2) * w.1) ^ 2 := by
    have hn := pow_pos d.n0 2
    have h5 : (w.2.1 ^ 2 + w.2.2 ^ 2) * (d.n₀ ^ 2 + 1) ≤ w.1 ^ 2 * (d.n₀ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right h2.le (by positivity)
    have h6 : 0 < w.1 ^ 2 := by positivity
    calc (2 * d.n₀ * (w.2.1 * d.x + w.2.2 * d.q)) ^ 2
        = 4 * d.n₀ ^ 2 * (w.2.1 * d.x + w.2.2 * d.q) ^ 2 := by ring
      _ ≤ 4 * d.n₀ ^ 2 * (w.1 ^ 2 * (d.n₀ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (h3.trans h5) (by positivity)
      _ < _ := by nlinarith
  have h7 := abs_lt_of_sq_lt_sq h4 (by have := d.n0; positivity)
  linarith [(abs_lt.1 h7).2]

lemma cone_b {w : W} (h : InCone w) : InCone (R d.nb w) := by
  have h' := (cone_iff w).1 h
  exact (cone_iff _).2 ⟨by rw [d.h_b]; exact h'.1, by rw [B_R d.nbb]; exact h'.2⟩
lemma cone_c {w : W} (h : InCone w) : InCone (R nc w) := by
  have h' := (cone_iff w).1 h
  exact (cone_iff _).2 ⟨by rw [h_c]; exact h'.1, by rw [B_R ncc]; exact h'.2⟩

/-- `cos (2πk/m) ≤ cos (2π/m)` for `0 < k < m`. -/
lemma re_ζ_pow (hm : 3 ≤ m) {k : ℕ} (h0 : 0 < k) (hk : k < m) :
    (d.ζ ^ k).re ≤ d.C ^ 2 - d.S ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : d.ζ ^ k = Complex.exp ((k * (2 * π / m) : ℝ) * Complex.I) := by
    rw [d.ζ_eq hm, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : d.C ^ 2 - d.S ^ 2 = cos (2 * π / m) := by
    rw [show 2 * π / m = 2 * (π / m) by ring, cos_two_mul, ← d.hC]; linear_combination -d.hSC
  rw [h1, Complex.exp_ofReal_mul_I_re, h2]
  have hp := pi_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have hk2 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have e : (m : ℝ) * (2 * π / m) = 2 * π := by field_simp
  have hpos : 0 < 2 * π / m := by positivity
  by_cases h : k * (2 * π / m) ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi hpos.le h (by nlinarith)
  · rw [← cos_two_pi_sub]
    push Not at h
    refine cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith) ?_
    nlinarith

/-- **The counting lemma.** For a vector `w` in the cone, at most one of the vectors `a (cb)ⁱ w`,
`i < m`, has first coordinate at most that of `w`. -/
lemma near_core (hm : 3 ≤ m) {w : W} (hw : InCone w) {i j : ℕ} (hi : i < m) (hj : j < m)
    {wi wj : W} (hi1 : wi.1 = w.1) (hj1 : wj.1 = w.1) (hi2 : d.ζ ^ i * u wi = u w)
    (hj2 : d.ζ ^ j * u wj = u w) (h1 : (R d.na wi).1 ≤ w.1) (h2 : (R d.na wj).1 ≤ w.1) :
    i = j := by
  wlog hij : i ≤ j generalizing i j wi wj
  · exact (this hj hi hj1 hi1 hj2 hi2 h2 h1 (by omega)).symm
  by_contra hne
  have hζ : ∀ k : ℕ, (d.ζ ^ k).re ^ 2 + (d.ζ ^ k).im ^ 2 = 1 := fun k => by
    have h := Complex.sq_norm (d.ζ ^ k)
    rw [norm_pow, (d.ζ_prim hm).norm'_eq_one (by omega), Complex.normSq_apply] at h
    simp only [one_pow] at h
    linarith
  set k := j - i with hk
  have hu : u wi = d.ζ ^ k * u wj := by
    have hne0 : d.ζ ^ i ≠ 0 := pow_ne_zero _ ((d.ζ_prim hm).ne_zero (by omega))
    apply mul_left_cancel₀ hne0
    rw [hi2, ← mul_assoc, ← pow_add, show i + k = j by omega, hj2]
  have hn := d.n0
  have g : ∀ v : W, v.1 = w.1 → (R d.na v).1 ≤ w.1 → w.1 * d.n₀ ≤ v.2.1 * d.x + v.2.2 * d.q := by
    intro v hv h
    have : (R d.na v).1 = v.1 - 2 * B v d.na * d.n₀ := by simp [R, na]
    rw [this, hv] at h
    have h3 : 0 ≤ B v d.na := by
      by_contra h4; push Not at h4; nlinarith
    simp only [B, na] at h3
    rw [hv] at h3; linarith
  have g1 := g wi hi1 h1
  have g2 := g wj hj1 h2
  -- write everything in terms of `wj`
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp only [u, Complex.mul_re, Complex.mul_im] at hre him
  have hz := hζ k
  have hc := d.re_ζ_pow hm (show 0 < k by omega) (show k < m by omega)
  have hwj : wj.2.1 ^ 2 + wj.2.2 ^ 2 = w.2.1 ^ 2 + w.2.2 ^ 2 := by
    have h3 := congrArg Complex.re hj2
    have h4 := congrArg Complex.im hj2
    simp only [u, Complex.mul_re, Complex.mul_im] at h3 h4
    rw [← h3, ← h4]
    linear_combination -(wj.2.1 ^ 2 + wj.2.2 ^ 2) * hζ j
  obtain ⟨hw1, hw2⟩ := hw
  rw [← hwj] at hw2
  rw [hre, him] at g1
  set α := (d.ζ ^ k).re
  set β := (d.ζ ^ k).im
  set s := wj.2.1
  set t := wj.2.2
  set x := d.x
  set q := d.q
  -- the sum of the two normal vectors
  set X := x * (1 + α) + q * β with hX
  set Y := q * (1 + α) - x * β with hY
  have g3 : 2 * (w.1 * d.n₀) ≤ s * X + t * Y := by rw [hX, hY]; linarith
  have g4 : (s * X + t * Y) ^ 2 ≤ (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) := by
    nlinarith [sq_nonneg (s * Y - t * X)]
  have g5 : X ^ 2 + Y ^ 2 = 2 * (d.n₀ ^ 2 + 1) * (1 + α) := by
    rw [hX, hY]
    linear_combination (x ^ 2 + q ^ 2) * hz - 2 * (1 + α) * d.hn
  have g6 : (d.n₀ ^ 2 + 1) * (1 + α) ≤ 2 * d.n₀ ^ 2 := by
    have h3 : (d.n₀ ^ 2 + 1) * (1 + α) ≤ (d.n₀ ^ 2 + 1) * (2 * d.C ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [d.hSC]) (by positivity)
    have h4 := d.key
    have h5 : d.n₀ ^ 2 * (d.S ^ 2 + d.C ^ 2) = d.n₀ ^ 2 := by rw [d.hSC, mul_one]
    linarith
  have g7 : (2 * (w.1 * d.n₀)) ^ 2 ≤ (s * X + t * Y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) g3 2
  have g8 : (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) ≤ (s ^ 2 + t ^ 2) * (4 * d.n₀ ^ 2) :=
    mul_le_mul_of_nonneg_left (by rw [g5]; linarith) (by positivity)
  have g9 : (s ^ 2 + t ^ 2) * (4 * d.n₀ ^ 2) < w.1 ^ 2 * (4 * d.n₀ ^ 2) :=
    mul_lt_mul_of_pos_right hw2 (by positivity)
  have e : (2 * (w.1 * d.n₀)) ^ 2 = w.1 ^ 2 * (4 * d.n₀ ^ 2) := by ring
  rw [e] at g7
  exact absurd (g7.trans (g4.trans g8)) (not_le.2 g9)

end Data

end NoShort
