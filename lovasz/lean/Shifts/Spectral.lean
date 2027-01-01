import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# The largest eigenvalue bounds the norm

`A` is a symmetric linear map on real functions on a finite set, and `U` is a closed subspace that it
preserves. If the eigenvalues of `A` on `U` are at most `l` in absolute value, `A` enlarges no function
in `U` by more than the factor `l`. The proof takes a unit vector of `U` at which the norm of `A f` is
largest.
-/

open Finset

namespace Shifts

theorem sq_le_of_eigen {ι : Type*} [Fintype ι] (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hAc : Continuous A)
    (U : Submodule ℝ (ι → ℝ)) (hU : IsClosed (U : Set (ι → ℝ))) (hAU : ∀ f ∈ U, A f ∈ U)
    (hsym : ∀ f g, ∑ x, A f x * g x = ∑ x, f x * A g x) {l : ℝ}
    (hl : ∀ f ∈ U, f ≠ 0 → ∀ t : ℝ, A f = t • f → |t| ≤ l) {f : ι → ℝ} (hf : f ∈ U) :
    ∑ x, A f x ^ 2 ≤ l ^ 2 * ∑ x, f x ^ 2 := by
  classical
  have hpos : ∀ g : ι → ℝ, 0 ≤ ∑ x, g x ^ 2 := fun g => sum_nonneg fun x _ => sq_nonneg _
  have hzero : ∀ g : ι → ℝ, ∑ x, g x ^ 2 = 0 → g = 0 := by
    intro g hg
    funext x
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (g x)).1 hg x (mem_univ x))
  by_cases hf0 : f = 0
  · subst hf0; simp
  -- the unit sphere of `U`
  let K : Set (ι → ℝ) := {g | g ∈ U ∧ ∑ x, g x ^ 2 = 1}
  have hKcl : IsClosed K := by
    refine hU.inter (isClosed_eq ?_ continuous_const)
    exact continuous_finsetSum _ fun x _ => (continuous_apply x).pow 2
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
    rintro g ⟨-, hg⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hg]
    exact single_le_sum (f := fun x => g x ^ 2) (fun y _ => sq_nonneg (g y)) (mem_univ x)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKb
  -- normalising
  have hnorm : ∀ g ∈ U, g ≠ 0 → (Real.sqrt (∑ x, g x ^ 2))⁻¹ • g ∈ K := by
    intro g hg hg0
    have h1 : ∑ x, g x ^ 2 ≠ 0 := fun h => hg0 (hzero g h)
    refine ⟨U.smul_mem _ hg, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, inv_pow, Real.sq_sqrt (hpos g)]
    exact inv_mul_cancel₀ h1
  have hq : Continuous fun g : ι → ℝ => ∑ x, A g x ^ 2 :=
    continuous_finsetSum _ fun x _ => ((continuous_apply x).comp hAc).pow 2
  obtain ⟨f₀, ⟨hf₀U, hf₀1⟩, hmax⟩ := hK.exists_isMaxOn ⟨_, hnorm f hf hf0⟩ hq.continuousOn
  set M := ∑ x, A f₀ x ^ 2 with hM
  have hM0 : 0 ≤ M := hpos _
  have hf₀0 : f₀ ≠ 0 := by
    rintro rfl
    simp at hf₀1
  have hall : ∀ g ∈ U, ∑ x, A g x ^ 2 ≤ M * ∑ x, g x ^ 2 := by
    intro g hg
    by_cases hg0 : g = 0
    · subst hg0; simp
    have h1 : 0 < ∑ x, g x ^ 2 := lt_of_le_of_ne (hpos g) fun h => hg0 (hzero g h.symm)
    have h2 := hmax (hnorm g hg hg0)
    simp only [Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, inv_pow,
      Real.sq_sqrt h1.le] at h2
    rwa [inv_mul_le_iff₀ h1, mul_comm] at h2
  -- `A (A f₀) = M f₀`
  have horth : ∀ g ∈ U, M * ∑ x, f₀ x * g x - ∑ x, A f₀ x * A g x = 0 := by
    intro g hg
    set p := M * ∑ x, f₀ x * g x - ∑ x, A f₀ x * A g x with hp
    set r := M * ∑ x, g x ^ 2 - ∑ x, A g x ^ 2 with hr
    have hr0 : 0 ≤ r := sub_nonneg.2 (hall g hg)
    have key : ∀ t : ℝ, 0 ≤ 2 * t * p + t ^ 2 * r := by
      intro t
      have h1 := hall (f₀ + t • g) (U.add_mem hf₀U (U.smul_mem t hg))
      have e1 : ∑ x, (f₀ + t • g) x ^ 2 = 1 + 2 * t * ∑ x, f₀ x * g x + t ^ 2 * ∑ x, g x ^ 2 := by
        rw [← hf₀1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have e2 : ∑ x, A (f₀ + t • g) x ^ 2 =
          M + 2 * t * ∑ x, A f₀ x * A g x + t ^ 2 * ∑ x, A g x ^ 2 := by
        rw [hM, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, e2] at h1
      have : 2 * t * p + t ^ 2 * r = M * (1 + 2 * t * ∑ x, f₀ x * g x + t ^ 2 * ∑ x, g x ^ 2) -
          (M + 2 * t * ∑ x, A f₀ x * A g x + t ^ 2 * ∑ x, A g x ^ 2) := by
        rw [hp, hr]; ring
      rw [this]; linarith
    by_contra hne
    have h1 := key (-p / (r + 1))
    have h2 : 0 < r + 1 := by linarith
    have h3 : 2 * (-p / (r + 1)) * p + (-p / (r + 1)) ^ 2 * r =
        -(p ^ 2 * (r + 2)) / (r + 1) ^ 2 := by
      field_simp; ring
    rw [h3] at h1
    have h4 : 0 < p ^ 2 * (r + 2) / (r + 1) ^ 2 := by
      have := sq_pos_of_ne_zero hne
      positivity
    rw [neg_div] at h1
    linarith
  have hAA : A (A f₀) = M • f₀ := by
    have hg : M • f₀ - A (A f₀) ∈ U := U.sub_mem (U.smul_mem _ hf₀U) (hAU _ (hAU _ hf₀U))
    have h1 := horth _ hg
    have h2 : ∑ x, (M • f₀ - A (A f₀)) x ^ 2 = 0 := by
      rw [← h1, ← hsym (A f₀), mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact (sub_eq_zero.1 (hzero _ h2)).symm
  -- so `√M` or `-√M` is an eigenvalue
  have hm2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0
  have hml : Real.sqrt M ≤ l := by
    by_cases h : A f₀ + Real.sqrt M • f₀ = 0
    · have h1 := hl f₀ hf₀U hf₀0 (-Real.sqrt M) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
      rwa [abs_neg, abs_of_nonneg (Real.sqrt_nonneg M)] at h1
    · have h1 := hl _ (U.add_mem (hAU _ hf₀U) (U.smul_mem (Real.sqrt M) hf₀U)) h (Real.sqrt M) (by
        rw [map_add, map_smul, hAA, smul_add, smul_smul, hm2, add_comm])
      rwa [abs_of_nonneg (Real.sqrt_nonneg M)] at h1
  have hMl : M ≤ l ^ 2 := by
    rw [← hm2, sq]
    exact mul_self_le_mul_self (Real.sqrt_nonneg M) hml
  exact (hall f hf).trans (mul_le_mul_of_nonneg_right hMl (hpos f))

end Shifts
