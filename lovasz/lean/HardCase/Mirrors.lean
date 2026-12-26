import HardCase.Runs
import HardCase.Ambient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Three reflections in `PGL(2, F)`: good words, the overlap of `⟨b, c⟩` with its conjugate, and the
order of `bc` (`lovasz/RANDOM_WALKS.md`, sections 2 and 3, `lovasz/UNIFORM.md`, section 4). -/

namespace HardCase

open Matrix MatrixGroups
open Classical

/-- `A`, `B`, `C` have trace 0 and determinant -1, `tr AB = -1`, `tr BC = -β`, `tr AC = -γ`. -/
structure Mir {R : Type*} [CommRing R] (A B C : GL (Fin 2) R) (β γ : R) : Prop where
  tA : A.1.trace = 0
  tB : B.1.trace = 0
  tC : C.1.trace = 0
  dA : A.1.det = -1
  dB : B.1.det = -1
  dC : C.1.det = -1
  ab : (A.1 * B.1).trace = -1
  bc : (B.1 * C.1).trace = -β
  ac : (A.1 * C.1).trace = -γ

section Ring
variable {R : Type*} [CommRing R]

omit [CommRing R] in
lemma mat_ext {x y : Matrix (Fin 2) (Fin 2) R} (h1 : x 0 0 = y 0 0) (h2 : x 0 1 = y 0 1)
    (h3 : x 1 0 = y 1 0) (h4 : x 1 1 = y 1 1) : x = y := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

lemma sq_one {Y : Matrix (Fin 2) (Fin 2) R} (h : Y.trace = 0) (hd : Y.det = -1) : Y * Y = 1 := by
  rw [trace_fin_two] at h
  rw [det_fin_two] at hd
  apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Y 0 0 * h - hd
  · linear_combination Y 0 1 * h
  · linear_combination Y 1 0 * h
  · linear_combination Y 1 1 * h - hd

lemma inv_self {Y : GL (Fin 2) R} (h : Y.1.trace = 0) (hd : Y.1.det = -1) : Y⁻¹ = Y :=
  inv_eq_of_mul_eq_one_right (Units.ext (sq_one h hd))

/-- conjugation by a reflection -/
lemma sandwich {Y Z : Matrix (Fin 2) (Fin 2) R} (M : Matrix (Fin 2) (Fin 2) R) (h : Y.trace = 0)
    (hd : Y.det = -1) (hZ : Z.trace = 0) :
    (Y * M * Y * Z).trace = (Y * Z).trace * (M * Y).trace - (M * Z).trace := by
  have h2 : Y 1 1 = -Y 0 0 := by rw [trace_fin_two] at h; linear_combination h
  have h3 : Z 1 1 = -Z 0 0 := by rw [trace_fin_two] at hZ; linear_combination hZ
  rw [det_fin_two, h2] at hd
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h2, h3]
  linear_combination (M 0 0 * Z 0 0 + M 0 1 * Z 1 0 + M 1 0 * Z 0 1 - M 1 1 * Z 0 0) * hd

/-- the vector `N` that `⟨b, c⟩` fixes up to sign -/
def nn (B C : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := B.1 * C.1 - C.1 * B.1

variable {A B C : GL (Fin 2) R} {β γ : R}

/-- `tr(NA)² = 4(β² + γ² + βγ - 3)` -/
lemma Mir.kappa (h : Mir A B C β γ) :
    (nn B C * A.1).trace ^ 2 = 4 * (β ^ 2 + γ ^ 2 + β * γ - 3) := by
  obtain ⟨tA, tB, tC, dA, dB, dC, ab, bc, ac⟩ := h
  have eA : A.1 1 1 = -A.1 0 0 := by rw [trace_fin_two] at tA; linear_combination tA
  have eB : B.1 1 1 = -B.1 0 0 := by rw [trace_fin_two] at tB; linear_combination tB
  have eC : C.1 1 1 = -C.1 0 0 := by rw [trace_fin_two] at tC; linear_combination tC
  rw [det_fin_two, eA] at dA
  rw [det_fin_two, eB] at dB
  rw [det_fin_two, eC] at dC
  simp only [nn, trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, eA, eB, eC]
    at ab bc ac ⊢
  generalize A.1 0 0 = a0 at *
  generalize A.1 0 1 = a1 at *
  generalize A.1 1 0 = a2 at *
  generalize B.1 0 0 = b0 at *
  generalize B.1 0 1 = b1 at *
  generalize B.1 1 0 = b2 at *
  generalize C.1 0 0 = c0 at *
  generalize C.1 0 1 = c1 at *
  generalize C.1 1 0 = c2 at *
  have hβ : β = -(b0 * c0 + b1 * c2 + (b2 * c1 + -b0 * -c0)) := by linear_combination bc
  have hγ : γ = -(a0 * c0 + a1 * c2 + (a2 * c1 + -a0 * -c0)) := by linear_combination ac
  set S := a0 * b0 + a1 * b2 + (a2 * b1 + -a0 * -b0) with hS
  have gram : ((((b0 * c0 + b1 * c2 - (c0 * b0 + c1 * b2)) * a0 +
      (b0 * c1 + b1 * -c0 - (c0 * b1 + c1 * -b0)) * a2 +
      ((b2 * c0 + -b0 * c2 - (c2 * b0 + -c0 * b2)) * a1 +
      (b2 * c1 + -b0 * -c0 - (c2 * b1 + -c0 * -b0)) * -a0)))) ^ 2 =
      4 * ((a0 * -a0 - a1 * a2) * β ^ 2 * (-1) + (b0 * -b0 - b1 * b2) * γ ^ 2 * (-1)
        + (c0 * -c0 - c1 * c2) * S ^ 2 * (-1)
        + 4 * (a0 * -a0 - a1 * a2) * (b0 * -b0 - b1 * b2) * (c0 * -c0 - c1 * c2) - S * β * γ) := by
    rw [hβ, hγ, hS]; ring
  rw [gram, dA, dB, dC, ab]; ring

lemma Mir.nn_sq (h : Mir A B C β γ) : nn B C * nn B C = (β ^ 2 - 4) • 1 := by
  obtain ⟨tA, tB, tC, dA, dB, dC, ab, bc, ac⟩ := h
  have eB : B.1 1 1 = -B.1 0 0 := by rw [trace_fin_two] at tB; linear_combination tB
  have eC : C.1 1 1 = -C.1 0 0 := by rw [trace_fin_two] at tC; linear_combination tC
  rw [det_fin_two, eB] at dB
  rw [det_fin_two, eC] at dC
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, eB, eC] at bc
  have hβ : β = -(B.1 0 0 * C.1 0 0 + B.1 0 1 * C.1 1 0 + (B.1 1 0 * C.1 0 1 + -B.1 0 0 * -C.1 0 0)) := by
    linear_combination bc
  have h4 : (4 : R) = 4 * (B.1 0 0 * -B.1 0 0 - B.1 0 1 * B.1 1 0) *
      (C.1 0 0 * -C.1 0 0 - C.1 0 1 * C.1 1 0) := by rw [dB, dC]; ring
  rw [h4, hβ]
  apply mat_ext <;>
    simp only [nn, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, eB, eC, Matrix.one_apply_eq, Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1)] <;> ring

/-- the product `gx` of a word in `a b`, `a c` -/
noncomputable def gword (A B C : GL (Fin 2) R) (x : ℕ → Bool) (n : ℕ) : GL (Fin 2) R :=
  walk A (fun i => if x i then B else C) n

/-- The three products with the mirrors follow the vector of `Runs.lean`. -/
lemma Mir.follow (h : Mir A B C β γ) (x : ℕ → Bool) (n : ℕ) :
    let M := (gword A B C x n)⁻¹.1 * nn B C * (gword A B C x n).1
    let κ := (nn B C * A.1).trace
    (M * A.1).trace = κ * (follow β γ x n).1 ∧ (M * B.1).trace = κ * (follow β γ x n).2.1 ∧
      (M * C.1).trace = κ * (follow β γ x n).2.2 := by
  have hBB := sq_one h.tB h.dB
  have hCC := sq_one h.tC h.dC
  have cy : ∀ X Y : GL (Fin 2) R, (X.1 * Y.1).trace = (Y.1 * X.1).trace := fun X Y =>
    Matrix.trace_mul_comm _ _
  have t2 : ∀ {Y : GL (Fin 2) R}, Y.1.trace = 0 → Y.1.det = -1 → (Y.1 * Y.1).trace = 2 := by
    intro Y h1 h2
    rw [sq_one h1 h2]; simp
  induction n with
  | zero =>
    refine ⟨by simp [gword, walk, HardCase.follow], ?_, ?_⟩
    · simp only [gword, walk, HardCase.follow, inv_one, Units.val_one, one_mul, mul_one, mul_zero, nn,
        sub_mul, trace_sub]
      rw [mul_assoc C.1, hBB, mul_one, Matrix.trace_mul_comm (B.1 * C.1), ← mul_assoc, hBB, one_mul,
        sub_self]
    · simp only [gword, walk, HardCase.follow, inv_one, Units.val_one, one_mul, mul_one, mul_zero, nn,
        sub_mul, trace_sub]
      rw [mul_assoc B.1, hCC, mul_one, Matrix.trace_mul_comm (C.1 * B.1), ← mul_assoc, hCC, one_mul,
        sub_self]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    set M := (gword A B C x n)⁻¹.1 * nn B C * (gword A B C x n).1 with hM
    have key : ∀ Y : GL (Fin 2) R, Y.1.trace = 0 → Y.1.det = -1 → (if x n then B else C) = Y →
        (gword A B C x (n + 1))⁻¹.1 * nn B C * (gword A B C x (n + 1)).1 =
          Y.1 * (A.1 * M * A.1) * Y.1 := by
      intro Y h1 h2 h3
      have e : gword A B C x (n + 1) = gword A B C x n * A * Y := by simp only [gword, walk, h3]
      rw [e, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_self h1 h2, inv_self h.tA h.dA, hM]
      simp only [Units.val_mul, mul_assoc]
    have a1 := sandwich M h.tA h.dA h.tA
    have a2 := sandwich M h.tA h.dA h.tB
    have a3 := sandwich M h.tA h.dA h.tC
    rw [t2 h.tA h.dA, i1] at a1
    rw [h.ab, i1, i2] at a2
    rw [h.ac, i1, i3] at a3
    cases hx : x n with
    | true =>
      rw [key B h.tB h.dB (by simp [hx])]
      refine ⟨?_, ?_, ?_⟩
      · rw [sandwich _ h.tB h.dB h.tA, cy B A, h.ab, a2, a1]
        simp only [HardCase.follow, hx, ite_true, stB]; ring
      · rw [sandwich _ h.tB h.dB h.tB, t2 h.tB h.dB, a2]
        simp only [HardCase.follow, hx, ite_true, stB]; ring
      · rw [sandwich _ h.tB h.dB h.tC, h.bc, a2, a3]
        simp only [HardCase.follow, hx, ite_true, stB]; ring
    | false =>
      rw [key C h.tC h.dC (by simp [hx])]
      refine ⟨?_, ?_, ?_⟩
      · rw [sandwich _ h.tC h.dC h.tA, cy C A, h.ac, a3, a1]
        simp only [HardCase.follow, hx, stC]; simp only [Bool.false_eq_true, ite_false]; ring
      · rw [sandwich _ h.tC h.dC h.tB, cy C B, h.bc, a3, a2]
        simp only [HardCase.follow, hx, stC]; simp only [Bool.false_eq_true, ite_false]; ring
      · rw [sandwich _ h.tC h.dC h.tC, t2 h.tC h.dC, a3]
        simp only [HardCase.follow, hx, stC]; simp only [Bool.false_eq_true, ite_false]; ring

/-- the elements that fix `N` up to sign -/
def nor (N : Matrix (Fin 2) (Fin 2) R) : Subgroup (GL (Fin 2) R) where
  carrier := {g | g.1 * N = N * g.1 ∨ g.1 * N = -(N * g.1)}
  one_mem' := by simp
  mul_mem' := by
    rintro x y hx hy
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    · right; rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, mul_assoc]
    · right; rw [mul_assoc, hy, ← mul_assoc, hx, neg_mul, mul_assoc]
    · left; rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]
  inv_mem' := by
    rintro x hx
    simp only [Set.mem_ofPred_eq] at *
    have h1 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    have h2 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    rcases hx with hx | hx
    · left
      calc _ = (x⁻¹).1 * (N * x.1) * (x⁻¹).1 := by simp only [mul_assoc, h2, mul_one]
        _ = _ := by rw [← hx]; simp only [← mul_assoc, h1, one_mul]
    · right
      calc _ = (x⁻¹).1 * (N * x.1) * (x⁻¹).1 := by simp only [mul_assoc, h2, mul_one]
        _ = _ := by rw [← neg_eq_iff_eq_neg.2 hx]; simp only [mul_neg, neg_mul, ← mul_assoc, h1, one_mul]

lemma nor_refl (h : Mir A B C β γ) : B ∈ nor (nn B C) ∧ C ∈ nor (nn B C) := by
  have hBB := sq_one h.tB h.dB
  have hCC := sq_one h.tC h.dC
  constructor <;> right <;> simp only [nn, mul_sub, sub_mul, ← mul_assoc, hBB, hCC, one_mul] <;>
    simp only [mul_assoc, hBB, hCC, mul_one, neg_sub]

lemma center_le_nor (N : Matrix (Fin 2) (Fin 2) R) : Subgroup.center (GL (Fin 2) R) ≤ nor N := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  rintro _ ⟨u, rfl⟩
  left
  rw [Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  simp [Matrix.scalar_apply, mul_comm]

end Ring

section Field
variable {F : Type} [Field F] {A B C : GL (Fin 2) F} {β γ : F}

/-- the class in `PGL(2, F)` -/
abbrev cl (g : GL (Fin 2) F) : PGL(2, F) := ProjGenLinGroup.mk g

lemma mem_nor {N : Matrix (Fin 2) (Fin 2) F} {g : GL (Fin 2) F}
    (h : cl g ∈ (nor N).map ProjGenLinGroup.mk) : g ∈ nor N := by
  obtain ⟨g', hg', e⟩ := h
  have : g'⁻¹ * g ∈ Subgroup.center (GL (Fin 2) F) := by
    rw [← ProjGenLinGroup.mk_eq_one, map_mul, map_inv, e, inv_mul_cancel]
  have := (nor N).mul_mem hg' (center_le_nor N this)
  rwa [mul_inv_cancel_left] at this

lemma dih_le (h : Mir A B C β γ) :
    Subgroup.closure {cl B, cl C} ≤ (nor (nn B C)).map ProjGenLinGroup.mk := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ (rfl | rfl)
  · exact ⟨B, (nor_refl h).1, rfl⟩
  · exact ⟨C, (nor_refl h).2, rfl⟩

/-- a nonempty good word in `D = ⟨b, c⟩` gives a zero of the vector -/
lemma Mir.word (h : Mir A B C β γ) (hκ : (nn B C * A.1).trace ≠ 0) (x : ℕ → Bool) (n : ℕ)
    (hm : cl (gword A B C x n) ∈ Subgroup.closure {cl B, cl C}) : (HardCase.follow β γ x n).2.1 = 0 := by
  have h1 := mem_nor (dih_le h hm)
  obtain ⟨-, h2, -⟩ := h.follow x n
  have h0 : (nn B C * B.1).trace = 0 := by
    have := (h.follow x 0).2.1
    simpa [gword, walk, HardCase.follow] using this
  have hi : (gword A B C x n)⁻¹.1 * (gword A B C x n).1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have h3 : ((gword A B C x n)⁻¹.1 * nn B C * (gword A B C x n).1 * B.1).trace = 0 := by
    rcases h1 with h1 | h1
    · rw [mul_assoc _ (nn B C), ← h1, ← mul_assoc, hi, one_mul, h0]
    · rw [mul_assoc _ (nn B C), ← neg_eq_iff_eq_neg.2 h1, mul_neg, ← mul_assoc, hi, one_mul, neg_mul,
        trace_neg, h0, neg_zero]
  rw [h3] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left hκ

/-- two matrices that do not commute have only scalars in common in their centralisers -/
lemma scalar_of {k N N' : Matrix (Fin 2) (Fin 2) F} (h : k * N = N * k) (h' : k * N' = N' * k)
    (hN : N * N' ≠ N' * N) : ∃ s : F, k = s • 1 := by
  by_contra hk
  have hv : ¬ (k 0 1 = 0 ∧ k 1 0 = 0 ∧ k 0 0 = k 1 1) := by
    rintro ⟨h1, h2, h3⟩
    exact hk ⟨k 0 0, by apply mat_ext <;> simp [h1, h2, h3]⟩
  apply hN
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have f00 := congrFun (congrFun h' 0) 0
  have f01 := congrFun (congrFun h' 0) 1
  have f10 := congrFun (congrFun h' 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 f00 f01 f10
  -- the three coordinates
  have c1 : k 0 1 * N 1 0 = k 1 0 * N 0 1 := by linear_combination e00
  have c2 : (k 0 0 - k 1 1) * N 0 1 = k 0 1 * (N 0 0 - N 1 1) := by linear_combination e01
  have c3 : (k 0 0 - k 1 1) * N 1 0 = k 1 0 * (N 0 0 - N 1 1) := by linear_combination -e10
  have d1 : k 0 1 * N' 1 0 = k 1 0 * N' 0 1 := by linear_combination f00
  have d2 : (k 0 0 - k 1 1) * N' 0 1 = k 0 1 * (N' 0 0 - N' 1 1) := by linear_combination f01
  have d3 : (k 0 0 - k 1 1) * N' 1 0 = k 1 0 * (N' 0 0 - N' 1 1) := by linear_combination -f10
  have goal : N 0 1 * N' 1 0 = N 1 0 * N' 0 1 ∧
      (N 0 0 - N 1 1) * N' 0 1 = N 0 1 * (N' 0 0 - N' 1 1) ∧
      (N 0 0 - N 1 1) * N' 1 0 = N 1 0 * (N' 0 0 - N' 1 1) := by
    by_cases h1 : k 0 1 = 0
    · by_cases h2 : k 1 0 = 0
      · have h3 : k 0 0 - k 1 1 ≠ 0 := fun h3 => hv ⟨h1, h2, sub_eq_zero.1 h3⟩
        rw [h1, zero_mul] at c2 d2
        rw [h2, zero_mul] at c3 d3
        have a1 := (mul_eq_zero.1 c2).resolve_left h3
        have a2 := (mul_eq_zero.1 d2).resolve_left h3
        have a3 := (mul_eq_zero.1 c3).resolve_left h3
        have a4 := (mul_eq_zero.1 d3).resolve_left h3
        simp [a1, a2, a3, a4]
      · rw [h1, zero_mul] at c1 d1
        have a1 := (mul_eq_zero.1 c1.symm).resolve_left h2
        have a2 := (mul_eq_zero.1 d1.symm).resolve_left h2
        refine ⟨by simp [a1, a2], by simp [a1, a2], mul_left_cancel₀ h2 ?_⟩
        linear_combination (-N' 1 0) * c3 + N 1 0 * d3
    · have g1 : N 0 1 * N' 1 0 = N 1 0 * N' 0 1 := mul_left_cancel₀ h1 (by
        linear_combination N 0 1 * d1 - N' 0 1 * c1)
      refine ⟨g1, mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h1 ?_⟩
      · linear_combination (-N' 0 1) * c2 + N 0 1 * d2
      · linear_combination (-N' 1 0) * c2 + N 1 0 * d2 + (k 0 0 - k 1 1) * g1
  obtain ⟨g1, g2, g3⟩ := goal
  apply mat_ext <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination g1
  · linear_combination g2
  · linear_combination -g3
  · linear_combination -g1

/-- the conditions that hold modulo all but finitely many primes -/
structure Generic (A B C : GL (Fin 2) F) (β γ : F) : Prop where
  two : (2 : F) ≠ 0
  kap : (nn B C * A.1).trace ≠ 0
  ov : γ ^ 2 + β * γ + 1 ≠ 0

lemma Mir.noncomm (h : Mir A B C β γ) (g : Generic A B C β γ) :
    nn B C * (A.1 * nn B C * A.1) ≠ A.1 * nn B C * A.1 * nn B C := by
  intro e
  set N := nn B C with hN
  have tN : N.trace = 0 := by rw [hN, nn, trace_sub, Matrix.trace_mul_comm, sub_self]
  -- `ANA = κA - N`
  have hAA := sq_one h.tA h.dA
  have s : A.1 * N * A.1 = (N * A.1).trace • A.1 - N := by
    have t1 := h.tA
    have d1 := h.dA
    rw [trace_fin_two] at t1 tN
    rw [det_fin_two] at d1
    have eA : A.1 1 1 = -A.1 0 0 := by linear_combination t1
    have eN : N 1 1 = -N 0 0 := by linear_combination tN
    rw [eA] at d1
    apply mat_ext <;> simp only [trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, eA, eN]
    · linear_combination N 0 0 * d1
    · linear_combination N 0 1 * d1
    · linear_combination N 1 0 * d1
    · linear_combination (-N 0 0) * d1
  rw [s, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_left_inj] at e
  have e2 : N * A.1 = A.1 * N := smul_right_injective _ g.kap e
  have e3 : (2 : F) • (N * A.1) = (N * A.1).trace • 1 := by
    have h1 : N * A.1 + A.1 * N = (N * A.1).trace • 1 := by
      have t1 := h.tA
      rw [trace_fin_two] at t1 tN
      have eA : A.1 1 1 = -A.1 0 0 := by linear_combination t1
      have eN : N 1 1 = -N 0 0 := by linear_combination tN
      apply mat_ext <;> simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, eA, eN] <;> ring
    rw [two_smul]; nth_rewrite 2 [e2]; exact h1
  have e4 : (2 : F) • (N * A.1) * ((2 : F) • (N * A.1)) = (4 * (β ^ 2 - 4)) • 1 := by
    rw [smul_mul_smul_comm]
    nth_rewrite 2 [e2]
    rw [mul_assoc, ← mul_assoc A.1, hAA, one_mul, h.nn_sq, smul_smul]
    norm_num
  rw [e3, smul_mul_smul_comm, one_mul, ← pow_two, h.kappa] at e4
  have e5 := congrFun (congrFun e4 0) 0
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at e5
  have : (2 : F) * 2 * (γ ^ 2 + β * γ + 1) = 0 := by linear_combination e5
  exact mul_ne_zero (mul_ne_zero g.two g.two) g.ov this

/-- `|D ∩ aDa| ≤ 4` -/
lemma Mir.overlap [Finite F] (h : Mir A B C β γ) (g : Generic A B C β γ) :
    Nat.card (Subgroup.closure {cl B, cl C} ⊓
      (Subgroup.closure {cl B, cl C}).map (MulAut.conj (cl A)).toMonoidHom : Subgroup PGL(2, F)) ≤ 4 := by
  set N := nn B C with hN
  set I := (Subgroup.closure {cl B, cl C} ⊓
      (Subgroup.closure {cl B, cl C}).map (MulAut.conj (cl A)).toMonoidHom : Subgroup PGL(2, F))
  have hA : A⁻¹ = A := inv_self h.tA h.dA
  have hAA := sq_one h.tA h.dA
  have lift : ∀ y : I, ∃ k : GL (Fin 2) F, cl k = y.1 ∧ k ∈ nor N ∧ A * k * A ∈ nor N := by
    rintro ⟨y, h1, z, h2, h3⟩
    obtain ⟨k, rfl⟩ := ProjGenLinGroup.mk_surjective y
    refine ⟨k, rfl, mem_nor (dih_le h h1), mem_nor (dih_le h ?_)⟩
    have h4 : cl A * z * (cl A)⁻¹ = cl k := h3
    have h5 : (cl A)⁻¹ = cl A := by rw [← map_inv, hA]
    have h6 : cl A * cl A = 1 := by nth_rewrite 1 [← h5]; exact inv_mul_cancel _
    have h7 : cl (A * k * A) = z := by
      have h8 : cl (A * k * A) = cl A * cl k * cl A := rfl
      rw [h8, ← h4, h5]
      simp only [mul_assoc, h6, mul_one]
      rw [← mul_assoc, h6, one_mul]
    rw [h7]; exact h2
  choose f hf1 hf2 hf3 using lift
  let s : I → Bool × Bool := fun y =>
    (decide ((f y).1 * N = N * (f y).1), decide ((A * f y * A).1 * N = N * (A * f y * A).1))
  have aux : ∀ x y : GL (Fin 2) F, x ∈ nor N → y ∈ nor N →
      (x.1 * N = N * x.1 ↔ y.1 * N = N * y.1) → (x⁻¹ * y).1 * N = N * (x⁻¹ * y).1 := by
    intro x y hx hy hs
    have h1 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    have h2 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    have key : ∀ ε : F, ε * ε = 1 → x.1 * N = ε • (N * x.1) → y.1 * N = ε • (N * y.1) →
        (x⁻¹ * y).1 * N = N * (x⁻¹ * y).1 := by
      intro ε hε ex ey
      have ex' : (x⁻¹).1 * N = ε • (N * (x⁻¹).1) := by
        calc _ = (x⁻¹).1 * (N * x.1) * (x⁻¹).1 := by simp only [mul_assoc, h2, mul_one]
          _ = (x⁻¹).1 * (ε • (x.1 * N)) * (x⁻¹).1 := by rw [ex, smul_smul, hε, one_smul]
          _ = _ := by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, h1, one_mul]
      rw [Units.val_mul, mul_assoc, ey, mul_smul_comm, ← mul_assoc, ex', smul_mul_assoc, smul_smul, hε,
        one_smul, mul_assoc]
    by_cases hc : x.1 * N = N * x.1
    · exact key 1 (one_mul 1) (by rw [one_smul]; exact hc) (by rw [one_smul]; exact hs.1 hc)
    · exact key (-1) (by norm_num) (by rw [neg_one_smul]; exact hx.resolve_left hc)
        (by rw [neg_one_smul]; exact hy.resolve_left fun h => hc (hs.2 h))
  have hinj : Function.Injective s := by
    intro x y hxy
    simp only [s, Prod.mk.injEq, decide_eq_decide] at hxy
    have h1 := aux _ _ (hf2 x) (hf2 y) hxy.1
    have h2 := aux _ _ (hf3 x) (hf3 y) hxy.2
    have e : (A * f x * A)⁻¹ * (A * f y * A) = A * ((f x)⁻¹ * f y) * A := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, hA]
      have : A * A = 1 := Units.ext hAA
      calc _ = A * ((f x)⁻¹ * (A * A) * f y) * A := by simp only [mul_assoc]
        _ = _ := by rw [this, mul_one]
    rw [e] at h2
    set k := (f x)⁻¹ * f y with hk
    have h3 : k.1 * (A.1 * N * A.1) = A.1 * N * A.1 * k.1 := by
      have h4 : A.1 * k.1 * A.1 * N = N * (A.1 * k.1 * A.1) := h2
      calc _ = A.1 * (A.1 * k.1 * A.1 * N) * A.1 := by
            simp only [← mul_assoc, hAA, one_mul]
        _ = _ := by rw [h4]; simp only [mul_assoc, hAA, mul_one]
    obtain ⟨r, hr⟩ := scalar_of h1 h3 (h.noncomm g)
    have h4 : cl k = 1 := by
      rw [ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
      intro z
      apply Units.ext
      change z.1 * k.1 = k.1 * z.1
      rw [hr]; simp
    have h5 : cl k = (cl (f x))⁻¹ * cl (f y) := by rw [← map_inv, ← map_mul]
    rw [h5, inv_mul_eq_one, hf1, hf1] at h4
    exact Subtype.ext h4
  calc Nat.card I ≤ Nat.card (Bool × Bool) := Nat.card_le_card_of_injective s hinj
    _ = 4 := by simp

/-- the sequence `sinh(nt)/sinh(t)` for `β = 2 cosh t` -/
def cheb {R : Type*} [CommRing R] (β : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => β * cheb β (n + 1) - cheb β n

/-- if `(bc)ⁿ = 1` then the sequence vanishes at `n` -/
lemma Mir.order (h : Mir A B C β γ) (hκ : (nn B C * A.1).trace ≠ 0) {n : ℕ}
    (hn : (cl B * cl C) ^ n = 1) : cheb β n = 0 := by
  set T := -(B.1 * C.1) with hT
  have hT2 : T * T = β • T - 1 := by
    have h1 : T.trace = β := by rw [hT, trace_neg, h.bc, neg_neg]
    have h2 : T.det = 1 := by
      rw [hT, Matrix.det_neg, det_mul, h.dB, h.dC]; norm_num
    rw [trace_fin_two] at h1
    rw [det_fin_two] at h2
    apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← h1]
    · linear_combination -h2
    · ring
    · ring
    · linear_combination -h2
  have pw : ∀ n, T ^ (n + 1) = cheb β (n + 1) • T - cheb β n • 1 := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ n ih =>
      rw [pow_succ, ih, sub_mul, smul_mul_assoc, hT2, smul_mul_assoc, one_mul, smul_sub, smul_smul]
      have : cheb β (n + 1 + 1) = β * cheb β (n + 1) - cheb β n := rfl
      rw [this, sub_smul, mul_comm β]
      abel
  rcases n with _ | n
  · rfl
  · rw [← map_mul, ← map_pow, ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar] at hn
    obtain ⟨u, hu⟩ := hn
    have e1 : (B.1 * C.1) ^ (n + 1) = u.1 • 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_mul] at this
      rw [← this, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j; simp [Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    have e2 : T ^ (n + 1) = ((-1) ^ (n + 1) * u.1) • 1 := by
      rw [hT, neg_pow, e1, ← smul_smul]
      ext i j
      rcases neg_one_pow_eq_or F (n + 1) with h | h <;>
        rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) F) (n + 1) with h' | h' <;>
        rcases Nat.even_or_odd (n + 1) with h'' | h'' <;> simp [h''.neg_one_pow]
    by_contra h0
    -- `T` is scalar, so `b` and `c` commute
    have e3 : T = ((cheb β (n + 1))⁻¹ * ((-1) ^ (n + 1) * u.1 + cheb β n)) • 1 := by
      have : cheb β (n + 1) • T = ((-1) ^ (n + 1) * u.1 + cheb β n) • 1 := by
        rw [add_smul, ← e2, pw]; abel
      rw [← smul_smul, ← this, smul_smul, inv_mul_cancel₀ h0, one_smul]
    apply hκ
    have hBB := sq_one h.tB h.dB
    have hCC := sq_one h.tC h.dC
    have e4 : ∃ r : F, B.1 * C.1 = r • 1 := ⟨_, by rw [← neg_neg (B.1 * C.1), ← hT, e3, ← neg_smul]⟩
    obtain ⟨r, hr⟩ := e4
    have e5 : C.1 * B.1 = B.1 * C.1 := by
      calc C.1 * B.1 = B.1 * (B.1 * C.1) * B.1 := by rw [← mul_assoc, hBB, one_mul]
        _ = _ := by rw [hr]; simp [hBB]
    rw [nn, e5, sub_self, zero_mul, trace_zero]

end Field

end HardCase
