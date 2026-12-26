import HardCase.Ambient
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Zariski density of the group in Theorem W3 of `lovasz/WIDER.md`.

The written proof says that the Lie algebra of the closure is `𝔰𝔩₃`. Here the closure is shown to
contain all elementary matrices, in the basis `e₁, e₂ + e₃, e₂ - e₃`. -/

namespace HardCase

open Matrix
open Classical

section General
variable {d : ℕ} {Γ : Subgroup (SpecialLinearGroup (Fin d) ℤ)}

/-- Polynomial families: infinitely many members are enough. -/
lemma InV.family' {x : Matrix (Fin d) (Fin d) ℂ} (M : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    {S : Set ℂ} (hS : S.Infinite) (hM : ∀ z ∈ S, InV Γ (x * M.map (Polynomial.eval z))) (z : ℂ) :
    InV Γ (x * M.map (Polynomial.eval z)) := by
  intro P hP
  let p : Polynomial ℂ := MvPolynomial.aeval
    (fun ij : Fin d × Fin d => ∑ k, Polynomial.C (x ij.1 k) * M k ij.2) P
  have key : ∀ z : ℂ, Polynomial.eval z p =
      MvPolynomial.aeval (fun ij => (x * M.map (Polynomial.eval z)) ij.1 ij.2) P := by
    intro z
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    congr 2
    funext ij
    simp [Matrix.mul_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [← key]
  have h0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (hS.mono fun z hz => ?_)
    change Polynomial.eval z p = 0
    rw [key]
    exact hM z hz P hP
  rw [h0, Polynomial.eval_zero]

/-- `x` can be multiplied to every matrix in the closure. -/
def Wt (Γ : Subgroup (SpecialLinearGroup (Fin d) ℤ)) (x : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ y, InV Γ y → InV Γ (y * x)

lemma Wt.mul {x y : Matrix (Fin d) (Fin d) ℂ} (hx : Wt Γ x) (hy : Wt Γ y) : Wt Γ (x * y) :=
  fun z hz => by rw [← mul_assoc]; exact hy _ (hx _ hz)

lemma Wt.one : Wt Γ (1 : Matrix (Fin d) (Fin d) ℂ) := fun z hz => by rwa [mul_one]

lemma Wt.family (M : Matrix (Fin d) (Fin d) (Polynomial ℂ)) {S : Set ℂ} (hS : S.Infinite)
    (hM : ∀ z ∈ S, Wt Γ (M.map (Polynomial.eval z))) (z : ℂ) : Wt Γ (M.map (Polynomial.eval z)) :=
  fun y hy => InV.family' M hS (fun z hz => hM z hz y hy) z

lemma Wt.of_mem {γ : SpecialLinearGroup (Fin d) ℤ} (h : γ ∈ Γ) :
    Wt Γ (γ.1.map (Int.cast : ℤ → ℂ)) := fun _ hy => hy.mul h

lemma Wt.of_nat (M : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (hM : ∀ n : ℕ, ∃ γ ∈ Γ, γ.1.map (Int.cast : ℤ → ℂ) = M.map (Polynomial.eval (n : ℂ))) (z : ℂ) :
    Wt Γ (M.map (Polynomial.eval z)) := by
  refine Wt.family M (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))) ?_ z
  rintro _ ⟨n, rfl⟩
  obtain ⟨γ, hγ, e⟩ := hM n
  rw [← e]; exact Wt.of_mem hγ

lemma InV.conj {y : Matrix (Fin d) (Fin d) ℂ} (hy : InV Γ y) {g g' : SpecialLinearGroup (Fin d) ℤ}
    (h : ∀ γ ∈ Γ, g * γ * g' ∈ Γ) :
    InV Γ (g.1.map (Int.cast : ℤ → ℂ) * y * g'.1.map (Int.cast : ℤ → ℂ)) := by
  intro P hP
  have key : ∀ y : Matrix (Fin d) (Fin d) ℂ,
      MvPolynomial.aeval (fun ij : Fin d × Fin d => y ij.1 ij.2) (MvPolynomial.aeval
        (fun ij : Fin d × Fin d => ∑ k, (∑ l, MvPolynomial.C ((g.1 ij.1 l : ℤ) : ℂ) *
          (MvPolynomial.X (l, k) : MvPolynomial (Fin d × Fin d) ℂ)) *
          MvPolynomial.C ((g'.1 k ij.2 : ℤ) : ℂ)) P) =
      MvPolynomial.aeval (fun ij => (g.1.map (Int.cast : ℤ → ℂ) * y *
        g'.1.map (Int.cast : ℤ → ℂ)) ij.1 ij.2) P := by
    intro y
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext ij
    simp [Matrix.mul_apply]
  rw [← key]
  refine hy _ fun δ hδ => ?_
  have h1 := key (δ.1.map (Int.cast : ℤ → ℂ))
  simp only [Matrix.map_apply] at h1
  rw [h1]
  have h2 := hP _ (h δ hδ)
  convert h2 using 3
  simp [Matrix.mul_apply]

/-- Conjugation by an element that normalises `Γ`. -/
lemma Wt.conj {x : Matrix (Fin d) (Fin d) ℂ} (hx : Wt Γ x) {g : SpecialLinearGroup (Fin d) ℤ}
    (h : ∀ γ ∈ Γ, g * γ * g⁻¹ ∈ Γ) (h' : ∀ γ ∈ Γ, g⁻¹ * γ * g ∈ Γ) :
    Wt Γ (g.1.map (Int.cast : ℤ → ℂ) * x * (g⁻¹).1.map (Int.cast : ℤ → ℂ)) := by
  intro y hy
  have h1 := (hx _ (hy.conj h')).conj h
  have e : g.1.map (Int.cast : ℤ → ℂ) * (g⁻¹).1.map (Int.cast : ℤ → ℂ) = 1 := by
    change g.1.map (Int.castRingHom ℂ) * (g⁻¹).1.map (Int.castRingHom ℂ) = 1
    rw [← Matrix.map_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]
    simp
  convert h1 using 1
  simp only [← mul_assoc, e, one_mul]

lemma InV.one : InV Γ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have := InV.of_mem Γ.one_mem
  convert this using 1
  ext i j; simp [Matrix.one_apply]

end General

lemma mk3 {R : Type*} {a b c d e f g h i a' b' c' d' e' f' g' h' i' : R} (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') (h5 : e = e') (h6 : f = f') (h7 : g = g') (h8 : h = h') (h9 : i = i') :
    !![a, b, c; d, e, f; g, h, i] = !![a', b', c'; d', e', f'; g', h', i'] := by
  subst_vars; rfl

/-- equality of products of explicit 3 × 3 matrices -/
macro "mat3" : tactic => `(tactic| (simp only [Matrix.mul_fin_three]; apply mk3 <;> ring))

set_option maxHeartbeats 1600000 in
/-- A set of 3 × 3 matrices closed under products that contains three families of transvections
contains all matrices of determinant 1. -/
lemma generate (V : Matrix (Fin 3) (Fin 3) ℂ → Prop) (h1 : V 1) (hm : ∀ x y, V x → V y → V (x * y))
    (hT : ∀ t, V !![1, 0, 0; t, 1, 0; 0, 0, 1])
    (hA : ∀ t, V !![1 - 2 * t, 4 * t, 0; -t, 2 * t + 1, 0; 0, 0, 1])
    (hB : ∀ t, V !![6 * t + 1, 4 * t, 8 * t; 15 * t, 10 * t + 1, 20 * t; -12 * t, -8 * t, 1 - 16 * t])
    (x : Matrix (Fin 3) (Fin 3) ℂ) (hx : x.det = 1) : V x := by
  have e12 : ∀ z, V !![1, z, 0; 0, 1, 0; 0, 0, 1] := fun z => by
    have := hm _ _ (hm _ _ (hT (-1 / 2)) (hA (z / 4))) (hT (1 / 2))
    convert this using 1; mat3
  have hP : ∀ z, V !![1 + 6 * z, 4 * z, 0; -9 * z, 1 - 6 * z, 0; 0, 0, 1] := fun z => by
    have := hm _ _ (hm _ _ (hT (-3 / 2)) (e12 (4 * z))) (hT (3 / 2))
    convert this using 1; mat3
  have hP' : ∀ z, V !![1 + 10 * z, -4 * z, 0; 25 * z, 1 - 10 * z, 0; 0, 0, 1] := fun z => by
    have := hm _ _ (hm _ _ (hT (5 / 2)) (e12 (-4 * z))) (hT (-5 / 2))
    convert this using 1; mat3
  have e23 : ∀ z, V !![1, 0, 0; 0, 1, z; 0, 0, 1] := fun z => by
    have s1 : V !![z/32 + 7, z/48 + 4, 8; 15 - 3*z/64, 11 - z/32, 20; -12, -8, -15] := by
      convert hm _ _ (hB 1) (hP (z / 192)) using 1; mat3
    have s2 : V !![1 - 15*z/32, -5*z/16, -2*z/3; 45*z/64, 15*z/32 + 1, z; 0, 0, 1] := by
      convert hm _ _ s1 (hB (-1)) using 1; mat3
    have s3 : V !![1 - z/2, -z/3, -2*z/3; 3*z/4, z/2 + 1, z; 0, 0, 1] := by
      convert hm _ _ (hP (-z / 192)) s2 using 1; mat3
    have s4 : V !![1, 0, -2*z/3; 0, 1, z; 0, 0, 1] := by
      convert hm _ _ s3 (hP (z / 12)) using 1; mat3
    have s5 : V !![1, 2/3, 0; 0, 1, z; 0, 0, 1] := by
      convert hm _ _ (e12 (2/3)) s4 using 1; mat3
    convert hm _ _ s5 (e12 (-2/3)) using 1; mat3
  have e32 : ∀ z, V !![1, 0, 0; 0, 1, 0; 0, z, 1] := fun z => by
    have s1 : V !![85*z/64 + 7, 4 - 17*z/32, 8; 425*z/128 + 15, 11 - 85*z/64, 20; -5*z/2 - 12, z - 8, -15] := by
      convert hm _ _ (hB 1) (hP' (z / 128)) using 1; mat3
    have s2 : V !![85*z/64 + 1, -17*z/32, 0; 425*z/128, 1 - 85*z/64, 0; -5*z/2, z, 1] := by
      convert hm _ _ s1 (hB (-1)) using 1; mat3
    have s3 : V !![5*z/4 + 1, -z/2, 0; 25*z/8, 1 - 5*z/4, 0; -5*z/2, z, 1] := by
      convert hm _ _ (hP' (-z / 128)) s2 using 1; mat3
    have s4 : V !![1, 0, 0; 0, 1, 0; -5*z/2, z, 1] := by
      convert hm _ _ s3 (hP' (z / -8)) using 1; mat3
    have s5 : V !![1, 0, 0; -5/2, 1, 0; -5*z/2, z, 1] := by
      convert hm _ _ (hT (-5/2)) s4 using 1; mat3
    convert hm _ _ s5 (hT (5/2)) using 1; mat3
  have e13 : ∀ z, V !![1, 0, z; 0, 1, 0; 0, 0, 1] := fun z => by
    have := hm _ _ (hm _ _ (hm _ _ (e12 1) (e23 z)) (e12 (-1))) (e23 (-z))
    convert this using 1; mat3
  have e31 : ∀ z, V !![1, 0, 0; 0, 1, 0; z, 0, 1] := fun z => by
    have := hm _ _ (hm _ _ (hm _ _ (e32 z) (hT 1)) (e32 (-z))) (hT (-1))
    convert this using 1; mat3
  have hel : ∀ i j : Fin 3, i ≠ j → ∀ z, V (transvection i j z) := by
    intro i j hij z
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false, Fin.mk_zero, Fin.mk_one] at hij
    · convert e12 z using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
    · convert e13 z using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
    · convert hT z using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
    · convert e23 z using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
    · convert e31 z using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
    · convert e32 z using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
  have hlist : ∀ L : List (TransvectionStruct (Fin 3) ℂ),
      V (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => simpa using h1
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons]
      exact hm _ _ (hel t.i t.j t.hij t.c) ih
  have d1 : ∀ p : ℂ, p ≠ 0 → V !![p, 0, 0; 0, p⁻¹, 0; 0, 0, 1] := fun p hp => by
    have := hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (e12 p) (hT (-p⁻¹))) (e12 p)) (e12 (-1))) (hT 1))
      (e12 (-1))
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hp]
  have d2 : ∀ p : ℂ, p ≠ 0 → V !![1, 0, 0; 0, p, 0; 0, 0, p⁻¹] := fun p hp => by
    have := hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (e23 p) (e32 (-p⁻¹))) (e23 p)) (e23 (-1))) (e32 1))
      (e23 (-1))
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hp]
  obtain ⟨L, L', D, rfl⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec x
  rw [det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    one_mul, mul_one, det_diagonal, Fin.prod_univ_three] at hx
  refine hm _ _ (hm _ _ (hlist L) ?_) (hlist L')
  have h0 : D 0 ≠ 0 := fun h => by simp [h] at hx
  have h01 : D 0 * D 1 ≠ 0 := fun h => by simp [h] at hx
  have := hm _ _ (d1 _ h0) (d2 _ h01)
  convert this using 1
  have e2 : D 2 = (D 0 * D 1)⁻¹ := (eq_inv_of_mul_eq_one_right hx)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, h0, e2]

end HardCase
