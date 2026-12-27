import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! The tiling group with orders `3, m, l` acts on `ℝ³` by reflections. Points of the tiling that are reached
from the first point by a walk without sharp turns lie in a cone, and the images of this cone under
`⟨b, c⟩` are disjoint. This replaces Lemma 8 of `SMALL_ORDERS.md` in the proof of `SPARSE.md`. -/

namespace Sparse

open Real

/-- Coordinates `(h, u, v)`: the values of a linear form at the three simple roots. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- the reflection that changes the sign of `u` -/
def rb (κ : ℝ) (f : P3) : P3 := (f.1 + f.2.1, -f.2.1, f.2.2 + κ * f.2.1)
/-- the reflection that changes the sign of `v` -/
def rc (κ μ : ℝ) (f : P3) : P3 := (f.1 + μ * f.2.2, f.2.1 + κ * f.2.2, -f.2.2)

lemma rb_rb (κ : ℝ) (f : P3) : rb κ (rb κ f) = f := by
  simp only [rb]; ext <;> simp
lemma rc_rc (κ μ : ℝ) (f : P3) : rc κ μ (rc κ μ f) = f := by
  simp only [rc]; ext <;> simp

/-- polar coordinates in the plane of `u, v` -/
noncomputable def pol (θ μ H r φ : ℝ) : P3 :=
  (H - r * ((μ + cos θ) / (2 * sin θ) * cos φ + sin φ / 2), r * sin φ, r * sin (θ - φ))

variable {θ μ : ℝ}

lemma rb_pol (H r φ : ℝ) : rb (2 * cos θ) (pol θ μ H r φ) = pol θ μ H r (-φ) := by
  simp only [rb, pol, sin_neg, cos_neg, sub_neg_eq_add, sin_sub, sin_add]
  ext <;> simp <;> ring

lemma rc_pol (hθ : sin θ ≠ 0) (H r φ : ℝ) :
    rc (2 * cos θ) μ (pol θ μ H r φ) = pol θ μ H r (2 * θ - φ) := by
  have h := sin_sq_add_cos_sq θ
  have e1 : sin (2 * θ - φ) = 2 * sin θ * cos θ * cos φ - (cos θ ^ 2 - sin θ ^ 2) * sin φ := by
    rw [sin_sub, sin_two_mul, cos_two_mul']
  have e2 : cos (2 * θ - φ) = (cos θ ^ 2 - sin θ ^ 2) * cos φ + 2 * sin θ * cos θ * sin φ := by
    rw [cos_sub, sin_two_mul, cos_two_mul']
  have e3 : sin (θ - (2 * θ - φ)) = -sin (θ - φ) := by rw [← sin_neg]; ring_nf
  simp only [rc, pol, e3]
  rw [e1, e2, sin_sub]
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; field_simp; ring_nf; rw [hc]; ring_nf
    have hc3 : cos θ ^ 3 = cos θ * (1 - sin θ ^ 2) := by rw [← hc]; ring
    try rw [hc3]
    try ring
  · simp only; ring_nf; rw [hc]; ring
  · simp only; ring

lemma pol_surj (hθ : sin θ ≠ 0) (f : P3) : ∃ H r φ, 0 ≤ r ∧ f = pol θ μ H r φ := by
  set z : ℂ := ⟨(f.2.2 + cos θ * f.2.1) / sin θ, f.2.1⟩ with hz
  have h1 : ‖z‖ * cos z.arg = (f.2.2 + cos θ * f.2.1) / sin θ := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * sin z.arg = f.2.1 := Complex.norm_mul_sin_arg z
  refine ⟨f.1 + ‖z‖ * ((μ + cos θ) / (2 * sin θ) * cos z.arg + sin z.arg / 2), ‖z‖, z.arg, norm_nonneg _, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [pol]
  · exact h2.symm
  · simp only [pol, sin_sub]
    have : ‖z‖ * (sin θ * cos z.arg - cos θ * sin z.arg) =
        sin θ * (‖z‖ * cos z.arg) - cos θ * (‖z‖ * sin z.arg) := by ring
    rw [this, h1, h2]; field_simp; ring

lemma pol_wedge (h0 : 0 < θ) (h1 : θ < π) {f : P3} (hu : 0 < f.2.1) (hv : 0 < f.2.2) :
    ∃ H r φ, 0 < r ∧ 0 < φ ∧ φ < θ ∧ f = pol θ μ H r φ := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  set z : ℂ := ⟨(f.2.2 + cos θ * f.2.1) / sin θ, f.2.1⟩ with hz
  have e1 : ‖z‖ * cos z.arg = (f.2.2 + cos θ * f.2.1) / sin θ := Complex.norm_mul_cos_arg z
  have e2 : ‖z‖ * sin z.arg = f.2.1 := Complex.norm_mul_sin_arg z
  have e3 : ‖z‖ * sin (θ - z.arg) = f.2.2 := by
    have : ‖z‖ * sin (θ - z.arg) = sin θ * (‖z‖ * cos z.arg) - cos θ * (‖z‖ * sin z.arg) := by
      rw [sin_sub]; ring
    rw [this, e1, e2]; field_simp; ring
  have hr : 0 < ‖z‖ := by
    rcases (norm_nonneg z).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at e2; exact absurd e2 hu.ne
  have s1 : 0 < sin z.arg := pos_of_mul_pos_right (by rw [e2]; exact hu) hr.le
  have s2 : 0 < sin (θ - z.arg) := pos_of_mul_pos_right (by rw [e3]; exact hv) hr.le
  have a1 := Complex.neg_pi_lt_arg z
  have a2 := Complex.arg_le_pi z
  have a3 : 0 < z.arg := by
    by_contra h
    exact absurd s1 (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) a1.le))
  have a4 : z.arg < θ := by
    by_contra h
    exact absurd s2 (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
  refine ⟨f.1 + ‖z‖ * ((μ + cos θ) / (2 * sin θ) * cos z.arg + sin z.arg / 2), ‖z‖, z.arg, hr, a3, a4, ?_⟩
  refine Prod.ext ?_ (Prod.ext e2.symm e3.symm)
  simp [pol]

/-- `rc ∘ rb` turns by `2θ`. -/
lemma turn_pol (hθ : sin θ ≠ 0) (n : ℕ) (H r φ : ℝ) :
    (fun f => rc (2 * cos θ) μ (rb (2 * cos θ) f))^[n] (pol θ μ H r φ) = pol θ μ H r (2 * θ * n + φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, rb_pol, rc_pol hθ]
    congr 1; push_cast; ring

/-- The order of the turn. -/
lemma turn_order {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (f : P3) :
    (fun f => rc (2 * cos (π / n)) μ (rb (2 * cos (π / n)) f))^[n] f = f := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : sin (π / n) ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    exact (div_lt_iff₀ (by linarith)).2 (by nlinarith [pi_pos])
  obtain ⟨H, r, φ, -, rfl⟩ := pol_surj (μ := μ) hs f
  rw [turn_pol hs]
  have e : 2 * (π / n) * n + φ = φ + 2 * π := by field_simp; ring
  have e2 : π / n - (φ + 2 * π) = π / n - φ - 2 * π := by ring
  rw [e]
  simp only [pol, e2, sin_add_two_pi, cos_add_two_pi, sin_sub_two_pi]

/-! ### The cone -/

/-- the reflection `a`, in the coordinates of `⟨b, c⟩` -/
def ra (lam : ℝ) (f : P3) : P3 := (-f.1, f.2.1 + f.1, f.2.2 + lam * f.1)

/-- the cone -/
def Cone (f : P3) : Prop := 0 < f.2.1 ∧ 0 < f.2.2 ∧ 0 ≤ f.1 + 3 / 2 * f.2.2

/-- `A cos x + B sin x` is at most its value at `t` between `t` and `2π - t`. -/
lemma cos_sin_le {A B t x : ℝ} (hB : 0 ≤ B) (ht0 : 0 < t) (ht : t ≤ π / 3) (hAB : B ≤ A * sin t)
    (h1 : t ≤ x) (h2 : x ≤ 2 * π - t) : A * cos x + B * sin x ≤ A * cos t + B * sin t := by
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hA : 0 ≤ A := by
    by_contra h; push Not at h
    nlinarith [mul_neg_of_neg_of_pos h hst]
  have hcos : cos x ≤ cos t := by
    rcases le_total x π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi ht0.le h h1
    · rw [← cos_two_pi_sub x]; exact cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith) (by linarith)
  rcases le_total π x with h | h
  · have hs : sin x ≤ 0 := by
      rw [← sin_sub_two_pi]; exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hcos hA, mul_nonneg hB hst.le, mul_nonneg hB (neg_nonneg.2 hs)]
  · have e1 := cos_sub_cos x t
    have e2 := sin_sub_sin x t
    have s1 : 0 ≤ sin ((x - t) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have s2 : sin t ≤ sin ((x + t) / 2) := by
      rcases le_total ((x + t) / 2) (π / 2) with h' | h'
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h' (by linarith)
      · rw [← sin_pi_sub ((x + t) / 2)]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have c1 := cos_le_one ((x + t) / 2)
    have k : 0 ≤ A * sin ((x + t) / 2) - B * cos ((x + t) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left s2 hA, mul_le_mul_of_nonneg_left c1 hB]
    nlinarith [mul_nonneg s1 k]

set_option maxHeartbeats 1600000 in
/-- **The cone is mapped into itself** by a turn that is not sharp, followed by `a`. -/
lemma cone_step {lam H r φ x : ℝ} (h0 : 0 < θ) (h21 : 21 * θ ≤ π) (hl : 8 / 5 ≤ lam) (hl2 : lam ≤ 2) (hr : 0 < r)
    (h1 : 0 < φ) (h2 : φ < θ) (hf : Cone (pol θ lam H r φ)) (hx : 3 * θ ≤ x) (hx' : x ≤ 2 * π - 3 * θ) :
    Cone (ra lam (pol θ lam H r x)) := by
  have hpi := pi_lt_d2
  have hS : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hC : 98 / 100 ≤ cos θ := by nlinarith [one_sub_sq_div_two_le_cos (x := θ)]
  have hC1 := cos_le_one θ
  have hSC := sin_sq_add_cos_sq θ
  have s3 : sin (3 * θ) = sin θ * (3 - 4 * sin θ ^ 2) := by rw [sin_three_mul]; ring
  have c3 : cos (3 * θ) = cos θ - 4 * sin θ ^ 2 * cos θ := by
    rw [cos_three_mul]
    have : cos θ ^ 3 = cos θ * (1 - sin θ ^ 2) := by rw [← hSC]; ring
    rw [this]; ring
  set C := cos θ with hCd
  set S := sin θ with hSd
  set A := (lam + C) / (2 * S) with hA
  have hAS : A * S = (lam + C) / 2 := by rw [hA]; field_simp
  have hA0 : 0 < A := by positivity
  set W := 3 / (3 * lam - 2) with hW
  have hlW : 0 < 3 * lam - 2 := by linarith
  have hW0 : 0 < W := by positivity
  have hW1 : W ≤ 108 / 100 := by rw [hW, div_le_iff₀ hlW]; linarith
  have hWl : W * (3 * lam - 2) = 3 := by rw [hW]; field_simp
  have hS2 : S ^ 2 ≤ 4 / 100 := by nlinarith
  have t0 : 0 < 3 * θ := by linarith
  have t1 : 3 * θ ≤ π / 3 := by linarith
  have q1 : A * sin (3 * θ) = (lam + C) / 2 * (3 - 4 * S ^ 2) := by rw [s3, ← hAS]; ring
  have k1 := cos_sin_le (A := A) (B := 1 / 2) (by norm_num) t0 t1 (by rw [q1]; nlinarith) hx hx'
  have k2 := cos_sin_le (A := A) (B := 1 / 2) (x := 2 * π - x) (by norm_num) t0 t1 (by rw [q1]; nlinarith)
    (by linarith) (by linarith)
  rw [cos_two_pi_sub, sin_two_pi_sub] at k2
  have k3 := cos_sin_le (A := A - W * S) (B := 1 / 2 + W * C) (by positivity) t0 t1 (by
    have : (A - W * S) * sin (3 * θ) = (lam + C) / 2 * (3 - 4 * S ^ 2) - W * S ^ 2 * (3 - 4 * S ^ 2) := by
      rw [sub_mul, q1, s3]; ring
    rw [this]
    have e1 : W * S ^ 2 * (3 - 4 * S ^ 2) ≤ 108 / 100 * (4 / 100) * 3 := by
      have : W * S ^ 2 ≤ 108 / 100 * (4 / 100) := mul_le_mul hW1 hS2 (sq_nonneg _) (by norm_num)
      nlinarith [mul_nonneg hW0.le (sq_nonneg S)]
    have e2 : W * C ≤ 108 / 100 := by nlinarith
    nlinarith) hx hx'
  -- the bound for the cone
  set F0 := A * cos (3 * θ) + 1 / 2 * sin (3 * θ) + W * (2 * S * C) with hF0
  have hnum : 0 ≤ 2 * C * (lam + C) + (lam + C) / 4 - 3 - 2 * W * C := by
    have : 98 / 100 * (3 / 2) ≤ C * (lam + C - W) := mul_le_mul hC (by linarith) (by norm_num) (by linarith)
    linarith
  have f1 : F0 ≤ A * C + 1 / 2 * S := by
    have : A * C + 1 / 2 * S - F0 = S * (2 * C * (lam + C) + 1 / 2 - (3 - 4 * S ^ 2) / 2 - 2 * W * C) := by
      rw [hF0, c3, s3]
      linear_combination (4 * S * C) * hAS
    have h3 : 0 ≤ S * (2 * C * (lam + C) + 1 / 2 - (3 - 4 * S ^ 2) / 2 - 2 * W * C) :=
      mul_nonneg hS.le (by linarith [sq_nonneg S])
    linarith
  have f2 : F0 ≤ A - 3 / 2 * S := by
    have h4 : S * ((lam + C) / 4) ≤ A * (1 - C) := by
      have : S ^ 2 * ((lam + C) / 4) ≤ (lam + C) / 2 * (1 - C) := by
        have : S ^ 2 = (1 - C) * (1 + C) := by linarith
        rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 hC1) (by linarith : 0 ≤ lam + C)]
      rw [← hAS] at this
      nlinarith
    have : A - 3 / 2 * S - F0 = A * (1 - C) +
        S * (2 * C * (lam + C) - 3 / 2 - (3 - 4 * S ^ 2) / 2 - 2 * W * C) := by
      rw [hF0, c3, s3]
      linear_combination (4 * S * C) * hAS
    have h3 : 0 ≤ S * ((lam + C) / 4) + S * (2 * C * (lam + C) - 3 / 2 - (3 - 4 * S ^ 2) / 2 - 2 * W * C) := by
      rw [← mul_add]; exact mul_nonneg hS.le (by linarith [sq_nonneg S])
    linarith
  have f0 : 0 < F0 := by
    have : 0 ≤ cos (3 * θ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have : 0 < sin (3 * θ) := sin_pos_of_pos_of_lt_pi t0 (by linarith)
    positivity
  have p1 : 0 < sin φ := sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have p2 : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hF : F0 ≤ A * cos φ + 1 / 2 * sin φ - 3 / 2 * sin (θ - φ) := by
    have e1 : S * (A * cos φ + 1 / 2 * sin φ - 3 / 2 * sin (θ - φ)) =
        (A - 3 / 2 * S) * sin (θ - φ) + (A * C + 1 / 2 * S) * sin φ := by
      rw [sin_sub]; ring
    have e2 : S ≤ sin (θ - φ) + sin φ := by
      have : S = sin (θ - φ) * cos φ + cos (θ - φ) * sin φ := by rw [← sin_add, sub_add_cancel]
      rw [this]
      nlinarith [cos_le_one φ, cos_le_one (θ - φ)]
    have e3 : S * F0 ≤ S * (A * cos φ + 1 / 2 * sin φ - 3 / 2 * sin (θ - φ)) := by
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right f2 p2.le, mul_le_mul_of_nonneg_right f1 p1.le]
    exact le_of_mul_le_mul_left e3 hS
  have hH : r * F0 ≤ H := by
    have h3 := hf.2.2
    simp only [pol] at h3
    have := mul_le_mul_of_nonneg_left hF hr.le
    nlinarith
  have hWS : 0 < W * (2 * S * C) := by positivity
  have hX : 0 < H - r * (A * cos x + sin x / 2) := by
    have : r * (A * cos x + sin x / 2) < r * F0 := mul_lt_mul_of_pos_left (by rw [hF0]; linarith) hr
    linarith
  have hY : 0 < H - r * (A * cos x - sin x / 2) := by
    have : r * (A * cos x - sin x / 2) < r * F0 := mul_lt_mul_of_pos_left (by rw [hF0]; linarith) hr
    linarith
  have hZ : 0 ≤ H - r * (A * cos x + sin x / 2) + W * (r * sin (θ - x)) := by
    have e1 : (A - W * S) * cos (3 * θ) + (1 / 2 + W * C) * sin (3 * θ) = F0 := by
      rw [hF0, c3, s3]
      have : C ^ 2 = 1 - S ^ 2 := by linarith
      ring_nf
    have e2 : r * ((A - W * S) * cos x + (1 / 2 + W * C) * sin x) ≤ r * F0 :=
      mul_le_mul_of_nonneg_left (by rw [← e1]; exact k3) hr.le
    have e3 : H - r * (A * cos x + sin x / 2) + W * (r * sin (θ - x)) =
        H - r * ((A - W * S) * cos x + (1 / 2 + W * C) * sin x) := by rw [sin_sub]; ring
    rw [e3]; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [ra, pol]; linarith
  · simp only [ra, pol]
    have : 0 < W * (r * sin (θ - x) + lam * (H - r * (A * cos x + sin x / 2))) := by
      nlinarith [mul_pos hX (by linarith : (0 : ℝ) < 1)]
    exact pos_of_mul_pos_right this hW0.le
  · simp only [ra, pol]
    have : 0 ≤ (3 * lam - 2) * (H - r * (A * cos x + sin x / 2) + W * (r * sin (θ - x))) :=
      mul_nonneg hlW.le hZ
    nlinarith

/-- the first neighbour is in the cone -/
lemma cone_one {lam : ℝ} (hl : 8 / 5 ≤ lam) : Cone (ra lam (1, 0, 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ra] <;> linarith

/-- **The images of the cone under the dihedral group are disjoint.** The number `j` counts turns by `2θ`;
`x` is `2jθ + φ` or `2jθ - φ`. -/
lemma cone_unique {m j : ℕ} {H r φ x : ℝ} (hθ : θ = π / m) (hm : 2 ≤ m) (hr : 0 < r) (h1 : 0 < φ) (h2 : φ < θ)
    (hj : j < m) (hx : x = 2 * θ * j + φ ∨ x = 2 * θ * j - φ) (hf : Cone (pol θ μ H r x)) :
    j = 0 ∧ x = φ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmθ : θ * m = π := by rw [hθ]; field_simp
  have h0 : 0 < θ := by linarith
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have s1 : 0 < sin x := pos_of_mul_pos_right (by have := hf.1; simpa [pol] using this) hr.le
  have s2 : 0 < sin (θ - x) := pos_of_mul_pos_right (by have := hf.2.1; simpa [pol] using this) hr.le
  have up : x < 2 * π := by rcases hx with h | h <;> rw [h] <;> nlinarith
  have low : -θ < x := by rcases hx with h | h <;> rw [h] <;> nlinarith
  have hπ : θ < π := by nlinarith
  have x0 : 0 < x := by
    by_contra h
    exact absurd s1 (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) (by linarith)))
  have x1 : x < π := by
    by_contra h
    have : sin x ≤ 0 := by
      rw [← sin_sub_two_pi]; exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  have x2 : x < θ := by
    by_contra h
    exact absurd s2 (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
  have hj1 : j = 0 := by
    by_contra h
    have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    rcases hx with h | h <;> rw [h] at x2 <;> nlinarith
  subst hj1
  refine ⟨rfl, ?_⟩
  rcases hx with h | h
  · simpa using h
  · simp at h; linarith

end Sparse
