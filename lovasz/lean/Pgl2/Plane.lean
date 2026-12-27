import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Trace-zero `2 × 2` matrices over a field of characteristic not `2` (`lovasz/pgl2/PGL2.md`, section 2).
Two of them are orthogonal if they anticommute, and proportional if they commute. -/

namespace Pgl2

universe u v

variable {F : Type v} [Field F]

/-- `2 × 2` matrices -/
abbrev Mat (F : Type v) := Matrix (Fin 2) (Fin 2) F

/-- twice the bilinear form, as a scalar matrix -/
def br (X Y : Mat F) : Mat F := X * Y + Y * X

/-- the commutator -/
def cr (X Y : Mat F) : Mat F := X * Y - Y * X

lemma shape {X : Mat F} (h : X.trace = 0) : X = !![X 0 0, X 0 1; X 1 0, -X 0 0] := by
  rw [Matrix.trace_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp
  linear_combination h

/-- the form of a trace-zero matrix as a hypothesis on entries -/
lemma e11 {X : Mat F} (h : X.trace = 0) : X 1 1 = -X 0 0 := by
  rw [Matrix.trace_fin_two] at h; linear_combination h

lemma br_comm (X Y : Mat F) : br X Y = br Y X := add_comm _ _

lemma br_scalar {X Y : Mat F} (hX : X.trace = 0) (hY : Y.trace = 0) : ∃ s : F, br X Y = s • 1 := by
  refine ⟨2 * X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1, ?_⟩
  have := e11 hX; have := e11 hY
  ext i j; fin_cases i <;> fin_cases j <;> simp [br, Matrix.mul_apply, Fin.sum_univ_two, *] <;> ring

lemma cr_trace (X Y : Mat F) : (cr X Y).trace = 0 := by
  rw [cr, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Commuting trace-zero matrices are proportional. -/
lemma prop_of_comm (h2 : (2 : F) ≠ 0) {X Y : Mat F} (hX : X.trace = 0) (hY : Y.trace = 0) (hX0 : X ≠ 0)
    (h : X * Y = Y * X) : ∃ r : F, Y = r • X := by
  have x1 := e11 hX; have y1 := e11 hY
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  have h3 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, x1, y1] at h0 h1 h3
  have k0 : X 0 1 * Y 1 0 = X 1 0 * Y 0 1 := by linear_combination h0
  have k1 : X 0 0 * Y 0 1 = X 0 1 * Y 0 0 := mul_left_cancel₀ h2 (by linear_combination h1)
  have k2 : X 0 0 * Y 1 0 = X 1 0 * Y 0 0 := mul_left_cancel₀ h2 (by linear_combination -h3)
  have fin : ∀ r : F, Y 0 0 = r * X 0 0 → Y 0 1 = r * X 0 1 → Y 1 0 = r * X 1 0 → Y = r • X := by
    intro r a1 a2 a3
    ext i j; fin_cases i <;> fin_cases j <;> simp [*]
  by_cases p : X 0 0 = 0
  · by_cases q : X 0 1 = 0
    · have r : X 1 0 ≠ 0 := fun r => hX0 (by rw [shape hX, p, q, r]; ext i j; fin_cases i <;> fin_cases j <;> simp)
      refine ⟨Y 1 0 / X 1 0, fin _ ?_ ?_ ?_⟩ <;> field_simp
      · linear_combination -k2
      · linear_combination -k0
    · refine ⟨Y 0 1 / X 0 1, fin _ ?_ ?_ ?_⟩ <;> field_simp
      · linear_combination -k1
      · linear_combination k0
  · refine ⟨Y 0 0 / X 0 0, fin _ ?_ ?_ ?_⟩ <;> field_simp
    · linear_combination k1
    · linear_combination k2

/-- A matrix orthogonal to two independent ones is a multiple of their commutator. -/
lemma prop_cr (h2 : (2 : F) ≠ 0) {X Y Q : Mat F} (hQ : Q.trace = 0) (h : cr X Y ≠ 0)
    (h1 : br Q X = 0) (h3 : br Q Y = 0) : ∃ r : F, Q = r • cr X Y := by
  refine prop_of_comm h2 (cr_trace X Y) hQ h ?_
  have a1 : Q * X = -(X * Q) := eq_neg_of_add_eq_zero_left h1
  have a2 : Q * Y = -(Y * Q) := eq_neg_of_add_eq_zero_left h3
  have b : ∀ X Y : Mat F, Q * X = -(X * Q) → Q * Y = -(Y * Q) → Q * (X * Y) = X * Y * Q := by
    intro X Y a1 a2
    rw [← mul_assoc, a1, neg_mul, mul_assoc, a2, mul_neg, neg_neg, mul_assoc]
  rw [cr, sub_mul, mul_sub, b X Y a1 a2, b Y X a2 a1]

/-- A matrix that commutes with two independent ones is a scalar. -/
lemma scalar_of_comm (h2 : (2 : F) ≠ 0) {X Y H : Mat F} (hX : X.trace = 0) (hY : Y.trace = 0) (h : cr X Y ≠ 0)
    (h1 : H * X = X * H) (h3 : H * Y = Y * H) : ∃ r : F, H = r • 1 := by
  have h' : X * Y ≠ Y * X := fun e => h (sub_eq_zero.2 e)
  have hX0 : X ≠ 0 := by rintro rfl; simp at h'
  have hY0 : Y ≠ 0 := by rintro rfl; simp at h'
  set H₀ := H - (H.trace / 2) • (1 : Mat F) with hH
  have t0 : H₀.trace = 0 := by
    rw [hH, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]; simp; field_simp; ring
  have c : ∀ X : Mat F, H * X = X * H → X * H₀ = H₀ * X := by
    intro X e; rw [hH, mul_sub, sub_mul, e]; simp
  obtain ⟨r, hr⟩ := prop_of_comm h2 hX t0 hX0 (c X h1)
  obtain ⟨s, hs⟩ := prop_of_comm h2 hY t0 hY0 (c Y h3)
  by_cases hr0 : r = 0
  · refine ⟨H.trace / 2, ?_⟩
    rw [hr0, zero_smul] at hr
    exact sub_eq_zero.1 (hH.symm.trans hr)
  · exfalso
    apply h'
    have : X = (r⁻¹ * s) • Y := by rw [mul_smul, ← hs, hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    rw [this]; simp

lemma sq_zero (h2 : (2 : F) ≠ 0) {W : Mat F} (h : br W W = 0) : W * W = 0 := by
  have : (2 : F) • (W * W) = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.1 this).resolve_left h2

lemma br_add (X Y Z : Mat F) : br (X + Y) Z = br X Z + br Y Z := by simp only [br]; noncomm_ring
lemma br_smul (r : F) (X Z : Mat F) : br (r • X) Z = r • br X Z := by simp [br, smul_add]
lemma br_sub (X Y Z : Mat F) : br (X - Y) Z = br X Z - br Y Z := by simp only [br]; noncomm_ring
lemma br_neg (X Z : Mat F) : br (-X) Z = -br X Z := by simp only [br]; noncomm_ring

/-- Three different vectors with the same products with two independent ones and with themselves: they lie
on a line whose direction is isotropic and orthogonal to all of them. -/
lemma three (h2 : (2 : F) ≠ 0) {N P X₀ X₁ X₂ : Mat F} (h : cr N P ≠ 0)
    (t0 : X₀.trace = 0) (t1 : X₁.trace = 0) (t2 : X₂.trace = 0)
    (h01 : X₀ ≠ X₁) (h02 : X₀ ≠ X₂) (h12 : X₁ ≠ X₂)
    (n1 : br X₁ N = br X₀ N) (n2 : br X₂ N = br X₀ N) (p1 : br X₁ P = br X₀ P) (p2 : br X₂ P = br X₀ P)
    (q1 : br X₁ X₁ = br X₀ X₀) (q2 : br X₂ X₂ = br X₀ X₀) :
    cr N P * cr N P = 0 ∧ br X₀ (cr N P) = 0 := by
  set W := cr N P with hW
  have line : ∀ X : Mat F, X.trace = 0 → X₀ ≠ X → br X N = br X₀ N → br X P = br X₀ P → br X X = br X₀ X₀ →
      ∃ r : F, r ≠ 0 ∧ X = X₀ + r • W ∧ r • br W W + (2 : F) • br X₀ W = 0 := by
    intro X tX hne n p q
    obtain ⟨r, hr⟩ := prop_cr h2 (Q := X - X₀) (by rw [Matrix.trace_sub, tX, t0, sub_zero]) h
      (by rw [br_sub, n, sub_self]) (by rw [br_sub, p, sub_self])
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [zero_smul] at hr; exact hne (sub_eq_zero.1 hr).symm
    have e : X = X₀ + r • W := by rw [← hr]; abel
    refine ⟨r, hr0, e, ?_⟩
    have q' : r • (r • br W W + (2 : F) • br X₀ W) = 0 := by
      have k : br (X₀ + r • W) (X₀ + r • W) = br X₀ X₀ + r • (r • br W W + (2 : F) • br X₀ W) := by
        simp only [br, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
      rw [e, k] at q
      exact add_eq_left.1 q
    exact (smul_eq_zero.1 q').resolve_left hr0
  obtain ⟨r, hr0, e1, f1⟩ := line X₁ t1 h01 n1 p1 q1
  obtain ⟨s, hs0, e2, f2⟩ := line X₂ t2 h02 n2 p2 q2
  have hrs : r - s ≠ 0 := fun h => h12 (by rw [e1, e2, sub_eq_zero.1 h])
  have w0 : br W W = 0 := by
    have : (r - s) • br W W = 0 := by
      rw [sub_smul]
      have := f1.trans f2.symm
      exact sub_eq_zero.2 (add_right_cancel this)
    exact (smul_eq_zero.1 this).resolve_left hrs
  refine ⟨sq_zero h2 w0, ?_⟩
  rw [w0, smul_zero, zero_add] at f1
  exact (smul_eq_zero.1 f1).resolve_left h2

/-- An isotropic vector and an invertible one are not both orthogonal to the same two independent vectors. -/
lemma no_iso (h2 : (2 : F) ≠ 0) {J N C W : Mat F} (h : cr J N ≠ 0) (tC : C.trace = 0) (tW : W.trace = 0)
    (hC : C * C ≠ 0) (c1 : br C J = 0) (c2 : br C N = 0) (w1 : br W J = 0) (w2 : br W N = 0) (hW : W ≠ 0)
    (hWW : W * W = 0) : False := by
  obtain ⟨r, hr⟩ := prop_cr h2 tC h c1 c2
  obtain ⟨s, hs⟩ := prop_cr h2 tW h w1 w2
  have hs0 : s ≠ 0 := by rintro rfl; exact hW (by rw [hs, zero_smul])
  have : cr J N * cr J N = 0 := by
    rw [hs, smul_mul_smul_comm] at hWW
    exact (smul_eq_zero.1 hWW).resolve_left (mul_ne_zero hs0 hs0)
  exact hC (by rw [hr, smul_mul_smul_comm, this, smul_zero])

/-! ### Groups that act by conjugation -/

section
variable {G : Type u} [Group G]

/-- `G` acts on the matrices, every element as conjugation by a matrix, and only `1` acts trivially. -/
structure Conj (ρ : G →* (Mat F ≃ₐ[F] Mat F)) : Prop where
  two : (2 : F) ≠ 0
  inner : ∀ g, ∃ H : Mat F, IsUnit H ∧ ∀ X, ρ g X * H = H * X
  faith : ∀ g, ρ g = 1 → g = 1

/-- `H` is a matrix of `g`. -/
def Im (ρ : G →* (Mat F ≃ₐ[F] Mat F)) (g : G) (H : Mat F) : Prop := IsUnit H ∧ ∀ X, ρ g X * H = H * X

variable {ρ : G →* (Mat F ≃ₐ[F] Mat F)}

lemma act_mul (g h : G) (X : Mat F) : ρ (g * h) X = ρ g (ρ h X) := by rw [map_mul]; rfl
lemma act_one (X : Mat F) : ρ (1 : G) X = X := by rw [map_one]; rfl
lemma act_inv (g : G) (X : Mat F) : ρ g⁻¹ (ρ g X) = X := by rw [← act_mul, inv_mul_cancel, act_one]
lemma act_inv' (g : G) (X : Mat F) : ρ g (ρ g⁻¹ X) = X := by rw [← act_mul, mul_inv_cancel, act_one]
lemma act_br (g : G) (X Y : Mat F) : ρ g (br X Y) = br (ρ g X) (ρ g Y) := by simp [br]
lemma act_cr (g : G) (X Y : Mat F) : ρ g (cr X Y) = cr (ρ g X) (ρ g Y) := by simp [cr]
lemma act_ne (g : G) {X : Mat F} (h : X ≠ 0) : ρ g X ≠ 0 := by simpa using h

lemma br_act (g : G) {X Y : Mat F} (tX : X.trace = 0) (tY : Y.trace = 0) : br (ρ g X) (ρ g Y) = br X Y := by
  obtain ⟨s, hs⟩ := br_scalar tX tY
  rw [← act_br, hs, map_smul, map_one]

variable (R : Conj ρ)
include R

lemma act_trace (g : G) (X : Mat F) : (ρ g X).trace = X.trace := by
  obtain ⟨H, ⟨u, rfl⟩, h⟩ := R.inner g
  have : ρ g X = u * X * (u⁻¹ : (Mat F)ˣ) := by rw [← h X, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- a matrix that commutes with all matrices -/
lemma scalar_of_all {H : Mat F} (h : ∀ X, H * X = X * H) : ∃ r : F, H = r • 1 := by
  refine scalar_of_comm R.two (X := !![0, 1; 0, 0]) (Y := !![0, 0; 1, 0]) (by simp [Matrix.trace_fin_two])
    (by simp [Matrix.trace_fin_two]) (fun e => ?_) (h _) (h _)
  have := congrFun (congrFun e 0) 0
  simp [cr] at this

/-- An element that fixes two independent vectors is `1`. -/
lemma eq_one {g : G} {X Y : Mat F} (tX : X.trace = 0) (tY : Y.trace = 0) (h : cr X Y ≠ 0)
    (h1 : ρ g X = X) (h3 : ρ g Y = Y) : g = 1 := by
  obtain ⟨H, hu, hH⟩ := R.inner g
  obtain ⟨r, hr⟩ := scalar_of_comm R.two tX tY h (by rw [← hH, h1]) (by rw [← hH, h3])
  refine R.faith g (AlgEquiv.ext fun Z => ?_)
  have := hH Z
  rw [hr] at this hu
  have hr0 : r ≠ 0 := by rintro rfl; simp at hu
  simp only [mul_smul_comm, mul_one, smul_mul_assoc, one_mul] at this
  exact smul_right_injective _ hr0 this

/-- two matrices of the same element -/
lemma im_unique {g : G} {H K : Mat F} (hH : Im ρ g H) (hK : Im ρ g K) : ∃ r : F, K = r • H := by
  obtain ⟨⟨u, rfl⟩, h⟩ := hH
  obtain ⟨r, hr⟩ := scalar_of_all R (H := (u⁻¹ : (Mat F)ˣ) * K) fun X => by
    have h1 : (u⁻¹ : (Mat F)ˣ) * ρ g X = X * (u⁻¹ : (Mat F)ˣ) := by
      have := h X
      calc (u⁻¹ : (Mat F)ˣ) * ρ g X = (u⁻¹ : (Mat F)ˣ) * (ρ g X * u) * (u⁻¹ : (Mat F)ˣ) := by
            rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [this, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, ← hK.2, ← mul_assoc, h1, mul_assoc]
  exact ⟨r, by rw [← mul_one (r • (u : Mat F)), smul_mul_assoc, ← mul_smul_comm, ← hr, ← mul_assoc, Units.mul_inv, one_mul]⟩

omit R in
lemma im_mul {g h : G} {H K : Mat F} (hH : Im ρ g H) (hK : Im ρ h K) : Im ρ (g * h) (H * K) := by
  refine ⟨hH.1.mul hK.1, fun X => ?_⟩
  rw [act_mul, ← mul_assoc, hH.2, mul_assoc, hK.2, mul_assoc]

omit R in
lemma im_conj {g : G} {H : Mat F} (hH : Im ρ g H) (h : G) : Im ρ (h * g * h⁻¹) (ρ h H) := by
  refine ⟨hH.1.map (ρ h), fun X => ?_⟩
  have := congrArg (ρ h) (hH.2 (ρ h⁻¹ X))
  rw [map_mul, map_mul, act_inv'] at this
  rw [act_mul, act_mul]; exact this

lemma im_ext {g h : G} {H : Mat F} (h1 : Im ρ g H) (h3 : Im ρ h H) : g = h := by
  have : ρ (h⁻¹ * g) = 1 := AlgEquiv.ext fun X => by
    have e : ρ g X = ρ h X := h1.1.mul_right_cancel ((h1.2 X).trans (h3.2 X).symm)
    rw [act_mul, e, act_inv]; rfl
  exact (inv_mul_eq_one.1 (R.faith _ this)).symm

omit R in
lemma cayley (H : Mat F) : H * H = H.trace • H - H.det • 1 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit R in
lemma im_one {r : F} (h : Im ρ (1 : G) (r • 1)) : r ≠ 0 := by
  rintro rfl; have := h.1; simp at this

/-- The matrix of an element with `g² = 1 ≠ g` has trace `0`. -/
lemma im_trace {g : G} (hg : g * g = 1) (h1 : g ≠ 1) {H : Mat F} (hH : Im ρ g H) : H.trace = 0 := by
  by_contra ht
  obtain ⟨r, hr⟩ := scalar_of_all R (H := H * H) fun X => by
    have := (im_mul hH hH).2 X
    rw [hg, act_one] at this; exact this.symm
  rw [cayley] at hr
  have e : H = (H.trace⁻¹ * (r + H.det)) • (1 : Mat F) := by
    rw [mul_smul, add_smul, ← hr, sub_add_cancel, smul_smul, inv_mul_cancel₀ ht, one_smul]
  refine h1 (R.faith g (AlgEquiv.ext fun X => ?_))
  have h3 := hH.2 X
  have : H * X = X * H := by rw [e]; simp
  exact hH.1.mul_right_cancel (h3.trans this)

/-- An involution reverses the vectors orthogonal to its matrix. -/
lemma neg_iff {g : G} {H X : Mat F} (hH : Im ρ g H) : ρ g X = -X ↔ br H X = 0 := by
  constructor
  · intro h
    have := hH.2 X
    rw [h, neg_mul] at this
    rw [br, ← this, neg_add_cancel]
  · intro h
    refine hH.1.mul_right_cancel ?_
    rw [hH.2, neg_mul]
    exact eq_neg_of_add_eq_zero_left h

lemma sq_ne {g : G} {H : Mat F} (hH : Im ρ g H) : H * H ≠ 0 := by
  have := hH.1.mul hH.1
  intro h; rw [h] at this; exact not_isUnit_zero this

/-- the axis of an element, from its matrix -/
def ax (M : Mat F) : Mat F := M - (M.trace / 2) • 1

lemma ax_trace (M : Mat F) : (ax M).trace = 0 := by
  have := R.two
  rw [ax, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]; simp; field_simp; ring

lemma im_inv {g : G} {M : Mat F} (hM : Im ρ g M) : Im ρ g⁻¹ (M.trace • 1 - M) := by
  have e : M * (M.trace • 1 - M) = M.det • 1 := by rw [mul_sub, cayley]; simp
  have e' : (M.trace • 1 - M) * M = M.det • 1 := by rw [sub_mul, cayley]; simp
  have hd : M.det ≠ 0 := by
    intro h; rw [h, zero_smul] at e
    have h1 := hM.1.mul_left_cancel (e.trans (mul_zero M).symm)
    have h3 := R.two
    have h5 : M = M.trace • 1 := (sub_eq_zero.1 h1).symm
    have h6 := hM.1.map Matrix.detMonoidHom
    rw [Matrix.coe_detMonoidHom, h] at h6
    exact not_isUnit_zero h6
  have hu : IsUnit (M.trace • 1 - M) := by
    refine isUnit_iff_exists.2 ⟨M.det⁻¹ • M, ?_, ?_⟩
    · rw [mul_smul_comm, e', smul_smul, inv_mul_cancel₀ hd, one_smul]
    · rw [smul_mul_assoc, e, smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine ⟨hu, fun X => ?_⟩
  refine hM.1.mul_left_cancel ?_
  have h1 := hM.2 (ρ g⁻¹ X)
  rw [act_inv'] at h1
  rw [← mul_assoc, ← h1, mul_assoc, e, ← mul_assoc, e]; simp

lemma trace_ne {g : G} (hg : g * g ≠ 1) {M : Mat F} (hM : Im ρ g M) : M.trace ≠ 0 := by
  intro h
  refine hg (R.faith _ (AlgEquiv.ext fun X => ?_))
  have h1 := im_mul hM hM
  rw [cayley, h, zero_smul, zero_sub] at h1
  have h3 := h1.2 X
  have h5 : -(M.det • (1 : Mat F)) * X = X * -(M.det • (1 : Mat F)) := by simp
  exact h1.1.mul_right_cancel (h3.trans h5)

/-- `h` fixes the axis of `g` iff it commutes with `g`. -/
lemma fix_iff {g : G} (hg : g * g ≠ 1) {M : Mat F} (hM : Im ρ g M) (h : G) :
    ρ h (ax M) = ax M ↔ h * g * h⁻¹ = g := by
  have e : ρ h (ax M) = ρ h M - (M.trace / 2) • 1 := by simp [ax]
  rw [e, ax, sub_left_inj]
  constructor
  · intro h1
    have := im_conj hM h
    rw [h1] at this
    exact im_ext R this hM
  · intro h1
    have := im_conj hM h
    rw [h1] at this
    obtain ⟨r, hr⟩ := im_unique R hM this
    have h3 := congrArg Matrix.trace hr
    rw [act_trace R, Matrix.trace_smul, smul_eq_mul] at h3
    have : r = 1 := mul_right_cancel₀ (trace_ne R hg hM) (by rw [one_mul]; exact h3.symm)
    rw [hr, this, one_smul]

/-- `h` reverses the axis of `g` iff it inverts `g`. -/
lemma rev_iff {g : G} (hg : g * g ≠ 1) {M : Mat F} (hM : Im ρ g M) (h : G) :
    ρ h (ax M) = -ax M ↔ h * g * h⁻¹ = g⁻¹ := by
  have h2 := R.two
  have e : ρ h (ax M) = ρ h M - (M.trace / 2) • 1 := by simp [ax]
  have e2 : -ax M = (M.trace • 1 - M) - (M.trace / 2) • 1 := by
    have : M.trace = M.trace / 2 + M.trace / 2 := by field_simp; ring
    rw [ax]; nth_rewrite 2 [this]; rw [add_smul]; abel
  rw [e, e2, sub_left_inj]
  constructor
  · intro h1
    have := im_conj hM h
    rw [h1] at this
    exact im_ext R this (im_inv R hM)
  · intro h1
    have := im_conj hM h
    rw [h1] at this
    obtain ⟨r, hr⟩ := im_unique R (im_inv R hM) this
    have h3 := congrArg Matrix.trace hr
    rw [act_trace R, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at h3
    have : r = 1 := mul_right_cancel₀ (trace_ne R hg hM) (by rw [one_mul]; simp at h3; linear_combination -h3)
    rw [hr, this, one_smul]

lemma ax_ne {g : G} (hg : g * g ≠ 1) {M : Mat F} (hM : Im ρ g M) : ax M ≠ 0 := by
  intro h
  have : M = (M.trace / 2) • 1 := sub_eq_zero.1 h
  refine hg ?_
  have h1 : g = 1 := R.faith g (AlgEquiv.ext fun X => by
    have h3 := hM.2 X
    have h5 : M * X = X * M := by rw [this]; simp
    exact hM.1.mul_right_cancel (h3.trans h5))
  rw [h1, one_mul]

end

end Pgl2
