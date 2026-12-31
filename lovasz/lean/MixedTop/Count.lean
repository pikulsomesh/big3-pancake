import MixedTop.Fix

/-! The double count of the points that are fixed by the reflections of a dihedral group: a set of
values with different residues modulo `e` has at most `(v / m) (f(m) + 1)` elements. -/

namespace MixedTop

open Finset Dense DenseSharp MixedLow
open scoped Classical

variable {G : Type*} [Group G] {a b r s u w : G} {m : ℕ} [NeZero m]

/-- `D` is dihedral, with the rotations `r^n`. -/
structure Dih (b r : G) (D : Subgroup G) (χ : G →* ℤˣ) : Prop where
  bD : b ∈ D
  rD : r ∈ D
  xb : χ b = -1
  xr : χ r = 1
  rot : ∀ x ∈ D, χ x = 1 → ∃ n : ℤ, x = r ^ n

variable {D : Subgroup G} {χ : G →* ℤˣ} [Fintype G]

/-- The elements that conjugate `a` into `D`. -/
noncomputable def Th (a : G) (D : Subgroup G) : Finset G := univ.filter fun x => x⁻¹ * a * x ∈ D

/-- Every reflection of `D` is fixed as often as `a`. -/
theorem mul_card_Th (H : Sys a b r s u w) (hm : orderOf r = m) (hodd : Odd m) (K : Dih b r D χ) :
    m * (Th a D).card ≤ ∑ j ∈ range m, (Fx r j).card := by
  have m0 := NeZero.pos m
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have e0 : w⁻¹ * a * w = b := by
    have h3 := H.w3
    have : w * b = a * w := by
      have h1 : w⁻¹ = w * w := inv_eq_of_mul_eq_one_left h3
      rw [H.wab, mul_inv_rev, ai, bi] at h1
      calc w * b = b * (a * b) := by rw [H.wab, mul_assoc]
        _ = b * (b * a * (b * a)) := by rw [h1]
        _ = a * w := by rw [H.wab]; simp only [← mul_assoc, H.b2, one_mul]
    rw [mul_assoc, ← this, inv_mul_cancel_left]
  -- the reflection `r^i b r^-i`
  have conj : ∀ i : ℕ, (univ.filter fun x => x⁻¹ * (r ^ (i : ℤ) * b * (r ^ (i : ℤ))⁻¹) * x ∈ D).card =
      (Th a D).card := by
    intro i
    refine card_bij (fun x _ => w * (r ^ (i : ℤ))⁻¹ * x) (fun x hx => ?_) (fun x _ y _ h => ?_)
      fun y hy => ⟨r ^ (i : ℤ) * w⁻¹ * y, ?_, by group⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hx := (mem_filter.1 hx).2
      rw [← e0] at hx
      convert hx using 1; group
    · exact mul_left_cancel h
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hy := (mem_filter.1 hy).2
      rw [← e0]
      convert hy using 1; group
  have c1 : m * (Th a D).card =
      ∑ i ∈ range m, (univ.filter fun x => x⁻¹ * (r ^ (i : ℤ) * b * (r ^ (i : ℤ))⁻¹) * x ∈ D).card := by
    rw [sum_congr rfl fun i _ => conj i, sum_const, card_range, smul_eq_mul]
  rw [c1]
  simp only [Fx, card_filter]
  rw [sum_comm, sum_comm (s := range m)]
  refine sum_le_sum fun x _ => ?_
  rw [← card_filter, ← card_filter]
  rcases ((range m).filter fun i : ℕ => x⁻¹ * (r ^ (i : ℤ) * b * (r ^ (i : ℤ))⁻¹) * x ∈ D).eq_empty_or_nonempty
    with h | ⟨i₀, hi₀⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  obtain ⟨-, h0⟩ := mem_filter.1 hi₀
  have mz : (m : ℤ) ≠ 0 := by exact_mod_cast m0.ne'
  have mz' : (0 : ℤ) < m := by exact_mod_cast m0
  refine card_le_card_of_injOn (fun i : ℕ => ((2 * (i : ℤ) - 2 * i₀) % m).toNat) (fun i hi => ?_)
    fun i hi j hj h => ?_
  · obtain ⟨-, h1⟩ := mem_filter.1 (mem_coe.1 hi)
    have n0 := Int.emod_nonneg (2 * (i : ℤ) - 2 * i₀) mz
    have n1 := Int.emod_lt_of_pos (2 * (i : ℤ) - 2 * i₀) mz'
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by simp only; omega), ?_⟩)
    simp only
    rw [Int.toNat_of_nonneg n0]
    have e1 : r ^ ((2 * (i : ℤ) - 2 * i₀) % m) =
        (r ^ (i : ℤ) * b * (r ^ (i : ℤ))⁻¹) * (r ^ (i₀ : ℤ) * b * (r ^ (i₀ : ℤ))⁻¹) := by
      rw [← hm, zpow_mod_orderOf]
      have h2 := H.br (-(i : ℤ) + i₀)
      rw [← zpow_neg, ← zpow_neg]
      calc _ = r ^ (i : ℤ) * r ^ (-(-(i : ℤ) + i₀)) * r ^ (-(i₀ : ℤ)) := by
            rw [← zpow_add, ← zpow_add]; congr 1; ring
        _ = _ := by rw [← h2, zpow_add]; simp only [mul_assoc]
    have h3 := D.mul_mem h1 h0
    have e2 : x⁻¹ * (r ^ (i : ℤ) * b * (r ^ (i : ℤ))⁻¹) * x *
        (x⁻¹ * (r ^ (i₀ : ℤ) * b * (r ^ (i₀ : ℤ))⁻¹) * x) =
          x⁻¹ * r ^ ((2 * (i : ℤ) - 2 * i₀) % m) * x := by rw [e1]; group
    rw [e2] at h3
    obtain ⟨n, hn⟩ := K.rot _ h3 (by
      rw [map_mul, map_mul, map_zpow, K.xr, one_zpow, mul_one, ← map_mul, inv_mul_cancel, map_one])
    exact Subgroup.mem_zpowers_iff.2 ⟨n, hn.symm⟩
  · have i1 := mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1
    have j1 := mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1
    have n0 := Int.emod_nonneg (2 * (i : ℤ) - 2 * i₀) mz
    have n0' := Int.emod_nonneg (2 * (j : ℤ) - 2 * i₀) mz
    simp only at h
    have h4 : (2 * (i : ℤ) - 2 * i₀) % m = (2 * (j : ℤ) - 2 * i₀) % m := by omega
    have h6 : (m : ℤ) ∣ 2 * ((i : ℤ) - j) := by
      have h5 := (Int.ModEq.symm h4).dvd
      convert h5 using 1; ring
    have h7 : (m : ℤ) ∣ (i : ℤ) - j := by
      refine IsCoprime.dvd_of_dvd_mul_left ?_ h6
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast (Nat.coprime_two_right.2 hodd)
    obtain ⟨k, hk⟩ := h7
    have : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h | h
      · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) mz'.le
        omega
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) mz'.le
        omega
    rw [this, mul_zero] at hk
    omega

end MixedTop
