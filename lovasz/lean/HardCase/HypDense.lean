import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Two hyperbolic matrices without a common eigenvector generate a Zariski dense subgroup of `SL₂`. -/

namespace HardCase

open Matrix

variable {R : Type*} [CommRing R]

/-- the image of `Γ` under `φ` is Zariski dense in `SL_d(ℂ)` -/
def ZDense (φ : R →+* ℂ) {d : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin d) R)) : Prop :=
  ∀ P : MvPolynomial (Fin d × Fin d) ℂ,
    (∀ γ ∈ Γ, MvPolynomial.aeval (fun ij => φ (γ.1 ij.1 ij.2)) P = 0) →
    ∀ g : SpecialLinearGroup (Fin d) ℂ, MvPolynomial.aeval (fun ij => g.1 ij.1 ij.2) P = 0

/-- `x` satisfies every polynomial equation that holds on `Γ` -/
def Cl (φ : R →+* ℂ) {d : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin d) R))
    (x : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ P : MvPolynomial (Fin d × Fin d) ℂ,
    (∀ γ ∈ Γ, MvPolynomial.aeval (fun ij => φ (γ.1 ij.1 ij.2)) P = 0) →
    MvPolynomial.aeval (fun ij => x ij.1 ij.2) P = 0

/-- `x` can be multiplied to every matrix of the closure -/
def Mt (φ : R →+* ℂ) {d : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin d) R))
    (x : Matrix (Fin d) (Fin d) ℂ) : Prop := ∀ y, Cl φ Γ y → Cl φ Γ (y * x)

variable {φ : R →+* ℂ} {d : ℕ} {Γ : Subgroup (SpecialLinearGroup (Fin d) R)}
  {x y : Matrix (Fin d) (Fin d) ℂ}

lemma Cl.one : Cl φ Γ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro P hP
  have h := hP 1 Γ.one_mem
  have e : (fun ij : Fin d × Fin d => (1 : Matrix (Fin d) (Fin d) ℂ) ij.1 ij.2) =
      fun ij => φ ((1 : SpecialLinearGroup (Fin d) R).1 ij.1 ij.2) := by
    funext ij
    simp [Matrix.one_apply, apply_ite φ]
  rw [e]; exact h

lemma Mt.mul (hx : Mt φ Γ x) (hy : Mt φ Γ y) : Mt φ Γ (x * y) := fun z hz => by
  rw [← mul_assoc]; exact hy _ (hx _ hz)

lemma Mt.of_mem {γ : SpecialLinearGroup (Fin d) R} (h : γ ∈ Γ) : Mt φ Γ (γ.1.map φ) := by
  intro y hy P hP
  have key : ∀ y : Matrix (Fin d) (Fin d) ℂ,
      MvPolynomial.aeval (fun ij : Fin d × Fin d => y ij.1 ij.2) (MvPolynomial.aeval
        (fun ij : Fin d × Fin d => ∑ k, (MvPolynomial.X (ij.1, k) : MvPolynomial (Fin d × Fin d) ℂ) *
          MvPolynomial.C (φ (γ.1 k ij.2))) P) =
      MvPolynomial.aeval (fun ij => (y * γ.1.map φ) ij.1 ij.2) P := by
    intro y
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext ij
    simp [Matrix.mul_apply]
  rw [← key]
  refine hy _ fun δ hδ => ?_
  have h1 := key (δ.1.map φ)
  simp only [Matrix.map_apply] at h1
  rw [h1]
  have h2 := hP _ (Γ.mul_mem hδ h)
  convert h2 using 3
  simp [Matrix.mul_apply]

lemma Cl.isClosed : IsClosed {x : Matrix (Fin d) (Fin d) ℂ | Cl φ Γ x} := by
  have : {x : Matrix (Fin d) (Fin d) ℂ | Cl φ Γ x} =
      ⋂ P : MvPolynomial (Fin d × Fin d) ℂ,
        ⋂ (_ : ∀ γ ∈ Γ, MvPolynomial.aeval (fun ij => φ (γ.1 ij.1 ij.2)) P = 0),
          {x | MvPolynomial.aeval (fun ij => x ij.1 ij.2) P = 0} := by
    ext x; simp only [Cl, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [this]
  refine isClosed_iInter fun P => isClosed_iInter fun _ => ?_
  refine isClosed_eq ?_ continuous_const
  have h1 := (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun ij : Fin d × Fin d => (continuous_apply_apply (ρ := fun _ _ => ℂ) ij.1 ij.2))
  refine h1.congr fun x => ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
    MvPolynomial.map_id]; rfl

lemma Mt.isClosed : IsClosed {x : Matrix (Fin d) (Fin d) ℂ | Mt φ Γ x} := by
  have : {x : Matrix (Fin d) (Fin d) ℂ | Mt φ Γ x} =
      ⋂ y : Matrix (Fin d) (Fin d) ℂ, ⋂ (_ : Cl φ Γ y), (fun x => y * x) ⁻¹' {x | Cl φ Γ x} := by
    ext x; simp only [Mt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    Cl.isClosed.preimage (continuous_const.matrix_mul continuous_id)

/-- A polynomial in the entries of `z E + z⁻¹ F` is a Laurent polynomial in `z`. -/
lemma laurent (E F : Matrix (Fin d) (Fin d) ℂ) (P : MvPolynomial (Fin d × Fin d) ℂ) :
    ∃ (k : ℕ) (p : Polynomial ℂ), ∀ z : ℂ, z ≠ 0 →
      p.eval z = z ^ k * MvPolynomial.aeval (fun ij => (z • E + z⁻¹ • F) ij.1 ij.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, fun z _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨k, p, hp⟩ := hP
    obtain ⟨l, q, hq⟩ := hQ
    refine ⟨k + l, Polynomial.X ^ l * p + Polynomial.X ^ k * q, fun z hz => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_X, hp z hz, hq z hz, map_add]
    ring
  | mul_X P ij hP =>
    obtain ⟨k, p, hp⟩ := hP
    refine ⟨k + 1, p * (Polynomial.X ^ 2 * Polynomial.C (E ij.1 ij.2) + Polynomial.C (F ij.1 ij.2)),
      fun z hz => ?_⟩
    rw [Polynomial.eval_mul, hp z hz, map_mul, MvPolynomial.aeval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    generalize MvPolynomial.aeval (fun ij => (z • E + z⁻¹ • F) ij.1 ij.2) P = v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The closure contains the whole torus of an element with an eigenvalue of infinite order. -/
lemma Mt.torus {E F : Matrix (Fin d) (Fin d) ℂ} {ℓ : ℂ} (h0 : ℓ ≠ 0)
    (hinj : Function.Injective fun n : ℕ => ℓ ^ n)
    (h : ∀ n : ℕ, Mt φ Γ (ℓ ^ n • E + (ℓ ^ n)⁻¹ • F)) (z : ℂ) (hz : z ≠ 0) :
    Mt φ Γ (z • E + z⁻¹ • F) := by
  intro y hy P hP
  obtain ⟨k, p, hp⟩ := laurent (y * E) (y * F) P
  have e : ∀ z : ℂ, y * (z • E + z⁻¹ • F) = z • (y * E) + z⁻¹ • (y * F) := fun z => by
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective hinj).mono ?_)
    rintro _ ⟨n, rfl⟩
    change p.eval (ℓ ^ n) = 0
    rw [hp _ (pow_ne_zero n h0), ← e, h n y hy P hP, mul_zero]
  have h1 := hp z hz
  rw [hp0, Polynomial.eval_zero, ← e] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero k hz)

lemma ext2 {S : Type*} {x y : Matrix (Fin 2) (Fin 2) S} (h1 : x 0 0 = y 0 0) (h2 : x 0 1 = y 0 1)
    (h3 : x 1 0 = y 1 0) (h4 : x 1 1 = y 1 1) : x = y := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- A closed set of 2 × 2 matrices that is closed under products and contains the diagonal torus and a
torus with idempotent `[[e, f], [g, 1 - e]]`, `f, g ≠ 0`, contains `SL₂(ℂ)`. -/
lemma two_tori (V : Matrix (Fin 2) (Fin 2) ℂ → Prop) (hcl : IsClosed {x | V x})
    (hm : ∀ x y, V x → V y → V (x * y)) (hD : ∀ z : ℂ, z ≠ 0 → V !![z, 0; 0, z⁻¹]) {e f g : ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hT : ∀ z : ℂ, z ≠ 0 → V !![z * e + z⁻¹ * (1 - e), (z - z⁻¹) * f; (z - z⁻¹) * g,
      z * (1 - e) + z⁻¹ * e]) (x : Matrix (Fin 2) (Fin 2) ℂ) (hx : x.det = 1) : V x := by
  -- `u = 1 + s² t`
  have cu : ∀ t : ℂ, ContinuousAt (fun s : ℂ => 1 + s ^ 2 * t) 0 := fun t => by fun_prop
  have hu : ∀ t : ℂ, (1 + (0 : ℂ) ^ 2 * t) ≠ 0 := fun t => by simp
  have cui : ∀ t : ℂ, ContinuousAt (fun s : ℂ => (1 + s ^ 2 * t)⁻¹) 0 := fun t =>
    (cu t).inv₀ (hu t)
  have ev : ∀ t : ℂ, ∀ᶠ s in nhdsWithin (0 : ℂ) {0}ᶜ, s ≠ 0 ∧ 1 + s ^ 2 * t ≠ 0 := fun t =>
    (eventually_mem_nhdsWithin.and (((cu t).eventually_ne (hu t)).filter_mono nhdsWithin_le_nhds))
  have lim : ∀ G : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContinuousAt G 0 →
      (∀ᶠ s in nhdsWithin (0 : ℂ) {0}ᶜ, V (G s)) → V (G 0) := fun G hG hV =>
    hcl.mem_of_tendsto (hG.tendsto.mono_left nhdsWithin_le_nhds) hV
  have hup : ∀ t : ℂ, V !![1, t; 0, 1] := by
    intro t
    set t' := t / (2 * f) with ht'
    have h1 := lim (fun s => !![(1 + s ^ 2 * t') * e + (1 + s ^ 2 * t')⁻¹ * (1 - e),
        t' * (2 + s ^ 2 * t') * (1 + s ^ 2 * t')⁻¹ * f;
        s ^ 4 * t' * (2 + s ^ 2 * t') * (1 + s ^ 2 * t')⁻¹ * g,
        (1 + s ^ 2 * t') * (1 - e) + (1 + s ^ 2 * t')⁻¹ * e]) (by
      have h1 := cu t'
      have h2 := cui t'
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) (by
      filter_upwards [ev t'] with s hs
      obtain ⟨hs, hu⟩ := hs
      have := hm _ _ (hm _ _ (hD s⁻¹ (inv_ne_zero hs)) (hT _ hu)) (hD s hs)
      convert this using 1
      rw [inv_inv, Matrix.mul_fin_two, Matrix.mul_fin_two]
      apply ext2 <;> simp <;> field_simp <;> ring)
    convert h1 using 1
    apply ext2 <;> simp [ht'] <;> field_simp
  have hlo : ∀ t : ℂ, V !![1, 0; t, 1] := by
    intro t
    set t' := t / (2 * g) with ht'
    have h1 := lim (fun s => !![(1 + s ^ 2 * t') * e + (1 + s ^ 2 * t')⁻¹ * (1 - e),
        s ^ 4 * t' * (2 + s ^ 2 * t') * (1 + s ^ 2 * t')⁻¹ * f;
        t' * (2 + s ^ 2 * t') * (1 + s ^ 2 * t')⁻¹ * g,
        (1 + s ^ 2 * t') * (1 - e) + (1 + s ^ 2 * t')⁻¹ * e]) (by
      have h1 := cu t'
      have h2 := cui t'
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) (by
      filter_upwards [ev t'] with s hs
      obtain ⟨hs, hu⟩ := hs
      have := hm _ _ (hm _ _ (hD s hs) (hT _ hu)) (hD s⁻¹ (inv_ne_zero hs))
      convert this using 1
      rw [inv_inv, Matrix.mul_fin_two, Matrix.mul_fin_two]
      apply ext2 <;> simp <;> field_simp <;> ring)
    convert h1 using 1
    apply ext2 <;> simp [ht'] <;> field_simp
  have main : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, x.det = 1 → x 1 0 ≠ 0 → V x := by
    intro x hx h0
    rw [det_fin_two] at hx
    have := hm _ _ (hm _ _ (hup ((x 0 0 - 1) / x 1 0)) (hlo (x 1 0))) (hup ((x 1 1 - 1) / x 1 0))
    convert this using 1
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    refine ext2 ?_ ?_ ?_ ?_
    · simp; field_simp; ring
    · simp; field_simp; linear_combination -hx
    · simp
    · simp; field_simp; ring
  by_cases h0 : x 1 0 = 0
  · have hx' := hx
    rw [det_fin_two, h0, mul_zero, sub_zero] at hx'
    have h1 : x 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hx'
    have := hm _ _ (hlo (-1)) (main (!![1, 0; 1, 1] * x) (by
      rw [det_mul, hx]; simp [det_fin_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]))
    convert this using 1
    rw [← mul_assoc, Matrix.mul_fin_two]
    simp [← Matrix.one_fin_two]
  · exact main x hx h0

/-- a basis of eigenvectors -/
lemma eigen {M : Matrix (Fin 2) (Fin 2) ℂ} {ℓ μ : ℂ} (hne : ℓ ≠ μ) (ht : M 0 0 + M 1 1 = ℓ + μ)
    (hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = ℓ * μ) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℂ, P * Q = 1 ∧ Q * P = 1 ∧ Q * M * P = !![ℓ, 0; 0, μ] := by
  have key : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 → M * P = P * !![ℓ, 0; 0, μ] →
      ∃ P Q : Matrix (Fin 2) (Fin 2) ℂ, P * Q = 1 ∧ Q * P = 1 ∧ Q * M * P = !![ℓ, 0; 0, μ] := by
    intro P hP h
    have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
    exact ⟨P, P⁻¹, Matrix.mul_nonsing_inv P hu, Matrix.nonsing_inv_mul P hu, by
      rw [mul_assoc, h, ← mul_assoc, Matrix.nonsing_inv_mul P hu, one_mul]⟩
  have hs : ℓ - μ ≠ 0 := sub_ne_zero.2 hne
  by_cases hb : M 0 1 = 0
  · rw [hb, zero_mul, sub_zero] at hd
    have : (M 0 0 - ℓ) * (M 0 0 - μ) = 0 := by linear_combination M 0 0 * ht - hd
    rcases mul_eq_zero.1 this with h | h
    · have h1 : M 0 0 = ℓ := sub_eq_zero.1 h
      have h2 : M 1 1 = μ := by linear_combination ht - h1
      refine key !![ℓ - μ, 0; M 1 0, 1] (by simpa [det_fin_two] using hs) ?_
      apply ext2 <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, hb] <;> ring
    · have h1 : M 0 0 = μ := sub_eq_zero.1 h
      have h2 : M 1 1 = ℓ := by linear_combination ht - h1
      refine key !![0, μ - ℓ; 1, M 1 0] (by simpa [det_fin_two, sub_eq_zero] using hne) ?_
      apply ext2 <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, hb] <;> ring
  · refine key !![M 0 1, M 0 1; ℓ - M 0 0, μ - M 0 0] (by
      rw [det_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one]
      have : M 0 1 * (μ - M 0 0) - M 0 1 * (ℓ - M 0 0) = -(M 0 1 * (ℓ - μ)) := by ring
      rw [this]; exact neg_ne_zero.2 (mul_ne_zero hb hs)) ?_
    apply ext2 <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination ℓ * ht - hd
    · linear_combination μ * ht - hd

end HardCase
