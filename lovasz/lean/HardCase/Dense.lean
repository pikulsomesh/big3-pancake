import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import HardCase.Spread

/-! The theorem of Bourgain and Varjú, as a statement, and tools to prove Zariski density. -/

namespace HardCase

open Matrix
open Classical

/-- `Γ ≤ SL_d(ℤ)` is Zariski dense in `SL_d`: a polynomial in the entries that vanishes on `Γ`
vanishes on `SL_d(ℂ)`. -/
def ZariskiDense {d : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin d) ℤ)) : Prop :=
  ∀ P : MvPolynomial (Fin d × Fin d) ℂ,
    (∀ γ ∈ Γ, MvPolynomial.aeval (fun ij => ((γ.1 ij.1 ij.2 : ℤ) : ℂ)) P = 0) →
    ∀ g : SpecialLinearGroup (Fin d) ℂ, MvPolynomial.aeval (fun ij => g.1 ij.1 ij.2) P = 0

/-- reduction modulo `q` -/
def red (d q : ℕ) : SpecialLinearGroup (Fin d) ℤ →* SpecialLinearGroup (Fin d) (ZMod q) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod q))

lemma toGL_red (d q : ℕ) (g : SpecialLinearGroup (Fin d) ℤ) (i j : Fin d) :
    (SpecialLinearGroup.toGL (red d q g)).1 i j = ((g.1 i j : ℤ) : ZMod q) := rfl

/-- **Published theorem, assumed where it is used** (J. Bourgain and P. P. Varjú, *Expansion in
`SL_d(ℤ/qℤ)`, `q` arbitrary*, arXiv 1006.3365, Theorem 1). A finite symmetric `S ⊂ SL_d(ℤ)` that
generates a Zariski dense subgroup `Γ` gives a family of expanders modulo all `q`, and `Γ` maps onto
`SL_d(ℤ/q)` for all `q` prime to some `q₀`. -/
def BourgainVarju : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ S : Finset (SpecialLinearGroup (Fin d) ℤ), (∀ x ∈ S, x⁻¹ ∈ S) →
    ZariskiDense (Subgroup.closure (S : Set (SpecialLinearGroup (Fin d) ℤ))) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 1 ≤ q → CayExpands (S.image (red d q)) ε) ∧
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, 1 ≤ q → q.Coprime q₀ →
      (Subgroup.closure (S : Set (SpecialLinearGroup (Fin d) ℤ))).map (red d q) = ⊤

/-- the matrix `x` satisfies every polynomial equation that holds on `Γ` -/
def InV {d : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin d) ℤ)) (x : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ P : MvPolynomial (Fin d × Fin d) ℂ,
    (∀ γ ∈ Γ, MvPolynomial.aeval (fun ij => ((γ.1 ij.1 ij.2 : ℤ) : ℂ)) P = 0) →
    MvPolynomial.aeval (fun ij => x ij.1 ij.2) P = 0

variable {d : ℕ} {Γ : Subgroup (SpecialLinearGroup (Fin d) ℤ)}

lemma InV.of_mem {γ : SpecialLinearGroup (Fin d) ℤ} (h : γ ∈ Γ) :
    InV Γ (γ.1.map (Int.cast : ℤ → ℂ)) := fun _ hP => hP γ h

lemma InV.mul {x : Matrix (Fin d) (Fin d) ℂ} (hx : InV Γ x) {γ : SpecialLinearGroup (Fin d) ℤ}
    (h : γ ∈ Γ) : InV Γ (x * γ.1.map (Int.cast : ℤ → ℂ)) := by
  intro P hP
  have key : ∀ y : Matrix (Fin d) (Fin d) ℂ,
      MvPolynomial.aeval (fun ij : Fin d × Fin d => y ij.1 ij.2) (MvPolynomial.aeval
        (fun ij : Fin d × Fin d => ∑ k, (MvPolynomial.X (ij.1, k) : MvPolynomial (Fin d × Fin d) ℂ) *
          MvPolynomial.C ((γ.1 k ij.2 : ℤ) : ℂ)) P) =
      MvPolynomial.aeval (fun ij => (y * γ.1.map (Int.cast : ℤ → ℂ)) ij.1 ij.2) P := by
    intro y
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext ij
    simp [Matrix.mul_apply]
  rw [← key]
  refine hx _ fun δ hδ => ?_
  have h1 := key (δ.1.map (Int.cast : ℤ → ℂ))
  simp only [Matrix.map_apply] at h1
  rw [h1]
  have h2 := hP (δ * γ) (Γ.mul_mem hδ h)
  convert h2 using 3
  simp [Matrix.mul_apply]

/-- A one-parameter family with polynomial entries that is in `Γ` at the natural numbers. -/
lemma InV.family {x : Matrix (Fin d) (Fin d) ℂ} (hx : InV Γ x)
    (M : Matrix (Fin d) (Fin d) (Polynomial ℂ))
    (hM : ∀ n : ℕ, ∃ γ ∈ Γ, γ.1.map (Int.cast : ℤ → ℂ) = M.map (Polynomial.eval (n : ℂ))) (z : ℂ) :
    InV Γ (x * M.map (Polynomial.eval z)) := by
  intro P hP
  let p : Polynomial ℂ := MvPolynomial.aeval
    (fun ij : Fin d × Fin d => ∑ k, Polynomial.C (x ij.1 k) * M k ij.2) P
  have key : ∀ z : ℂ, Polynomial.aeval z p =
      MvPolynomial.aeval (fun ij => (x * M.map (Polynomial.eval z)) ij.1 ij.2) P := by
    intro z
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext ij
    simp [Matrix.mul_apply, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
  rw [← key]
  have h0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))))
    rintro _ ⟨n, rfl⟩
    obtain ⟨γ, hγ, e⟩ := hM n
    change Polynomial.eval (n : ℂ) p = 0
    have := key n
    rw [Polynomial.coe_aeval_eq_eval] at this
    rw [this, ← e]
    exact hx.mul hγ P hP
  rw [h0, map_zero]

lemma dense_of_inV (h : ∀ g : SpecialLinearGroup (Fin d) ℂ, InV Γ g.1) : ZariskiDense Γ :=
  fun P hP g => h g P hP

/-- A subgroup of `SL₂(ℤ)` with `[[1, n], [0, 1]]` and `[[1, 0], [n, 1]]`, `n ≠ 0`, is Zariski
dense. -/
lemma dense_two {Γ : Subgroup (SpecialLinearGroup (Fin 2) ℤ)} {n : ℤ} (hn : n ≠ 0)
    {u l : SpecialLinearGroup (Fin 2) ℤ} (hu : u ∈ Γ) (hl : l ∈ Γ)
    (eu : u.1 = !![1, n; 0, 1]) (el : l.1 = !![1, 0; n, 1]) : ZariskiDense Γ := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have pu : ∀ k : ℕ, (u ^ k).1 = !![1, k * n; 0, 1] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih, eu]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have pl : ∀ k : ℕ, (l ^ k).1 = !![1, 0; k * n, 1] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih, el]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hU : ∀ x, InV Γ x → ∀ z : ℂ, InV Γ (x * !![1, z; 0, 1]) := by
    intro x hx z
    have := hx.family !![1, Polynomial.C (n : ℂ) * Polynomial.X; 0, 1] (fun k =>
      ⟨u ^ k, Γ.pow_mem hu k, by
        rw [pu]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]⟩) (z / n)
    convert this using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀, hn']
  have hL : ∀ x, InV Γ x → ∀ z : ℂ, InV Γ (x * !![1, 0; z, 1]) := by
    intro x hx z
    have := hx.family !![1, 0; Polynomial.C (n : ℂ) * Polynomial.X, 1] (fun k =>
      ⟨l ^ k, Γ.pow_mem hl k, by
        rw [pl]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]⟩) (z / n)
    convert this using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀, hn']
  have h1 : InV Γ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have := InV.of_mem Γ.one_mem
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have main : ∀ p q r s : ℂ, p * s - q * r = 1 → r ≠ 0 → InV Γ !![p, q; r, s] := by
    intro p q r s hdet hr
    have := hU _ (hL _ (hU _ h1 ((p - 1) / r)) r) ((s - 1) / r)
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; ring
    · field_simp; linear_combination -hdet
    · field_simp; ring
  refine dense_of_inV fun g => ?_
  have hd := g.2
  rw [det_fin_two] at hd
  have hg : g.1 = !![g.1 0 0, g.1 0 1; g.1 1 0, g.1 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hg]
  generalize g.1 0 0 = p at *
  generalize g.1 0 1 = q at *
  generalize g.1 1 0 = r at *
  generalize g.1 1 1 = s at *
  by_cases hr : r = 0
  · subst hr
    have hs : s ≠ 0 := by rintro rfl; simp at hd
    have := hL _ (main (p + q) q s s (by linear_combination hd) hs) (-1)
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact main p q r s hd hr

end HardCase
