import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! Among `2 ^ r` consecutive terms of a progression with difference 2, one is not divisible by any of `r`
given odd primes. This is a case of a theorem of Crittenden and Vanden Eynden (Proc. Amer. Math. Soc. 24, 1970):
if `r` arithmetic progressions cover `2 ^ r` consecutive integers, they cover all integers. For different primes
there is a short proof with roots of unity and a Vandermonde determinant. -/

namespace SquareNormal
open Finset

theorem exists_avoid (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (q : ℤ) :
    ∃ j : ℕ, j < 2 ^ P.card ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ q + 2 * (j : ℤ) := by
  classical
  by_contra hcon
  push Not at hcon
  let ζ : ℕ → ℂ := fun p => Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : ∀ p ∈ P, IsPrimitiveRoot (ζ p) p := fun p hp => Complex.isPrimitiveRoot_exp p (hP p hp).1.ne_zero
  have hζ0 : ∀ p, ζ p ≠ 0 := fun p => Complex.exp_ne_zero _
  let μ : Finset ℕ → ℂ := fun I => ∏ p ∈ I, ζ p ^ 2
  let c : Finset ℕ → ℂ := fun I => (-1) ^ I.card * ∏ p ∈ I, ζ p ^ q
  have hsum : ∀ j < 2 ^ P.card, ∑ I ∈ P.powerset, c I * μ I ^ j = 0 := by
    intro j hj
    obtain ⟨p, hp, hd⟩ := hcon j hj
    have h1 : ∏ p ∈ P, (1 - ζ p ^ (q + 2 * (j : ℤ))) = 0 :=
      prod_eq_zero hp (by rw [((hζ p hp).zpow_eq_one_iff_dvd _).2 hd, sub_self])
    rw [prod_sub] at h1
    rw [← h1]
    refine sum_congr rfl fun I _ => ?_
    simp only [c, μ, prod_const_one, one_mul, ← prod_pow, mul_assoc]
    congr 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [zpow_add₀ (hζ0 p), zpow_mul, zpow_ofNat, zpow_natCast]
  have hinj : ∀ I ∈ P.powerset, ∀ J ∈ P.powerset, μ I = μ J → I ⊆ J := by
    intro I hI J hJ h p hpI
    rw [mem_powerset] at hI hJ
    by_contra hpJ
    have hp := hI hpI
    set K := ∏ p' ∈ P.erase p, p' with hK
    have h1 : ∀ p' ∈ P, p' ≠ p → (ζ p' ^ 2) ^ K = 1 := by
      intro p' hp' hne
      rw [← pow_mul]
      exact ((hζ p' hp').pow_eq_one_iff_dvd _).2 ((dvd_prod_of_mem _ (mem_erase.2 ⟨hne, hp'⟩)).mul_left 2)
    have h2 : μ J ^ K = 1 := by
      rw [← prod_pow]
      exact prod_eq_one fun p' hp' => h1 p' (hJ hp') fun h => hpJ (h ▸ hp')
    have h3 : μ I ^ K = (ζ p ^ 2) ^ K := by
      rw [← prod_pow]
      exact prod_eq_single_of_mem p hpI fun p' hp' hne => h1 p' (hI hp') hne
    rw [h, h2, ← pow_mul, eq_comm, (hζ p hp).pow_eq_one_iff_dvd] at h3
    have hpp := (hP p hp).1
    rcases hpp.dvd_mul.1 h3 with h4 | h4
    · exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h4)
    · obtain ⟨p', hp', h5⟩ := (Nat.Prime.prime hpp).dvd_finsetProd_iff _ |>.1 h4
      rw [mem_erase] at hp'
      exact hp'.1 ((Nat.prime_dvd_prime_iff_eq hpp (hP p' hp'.2).1).1 h5).symm
  have e : Fin (2 ^ P.card) ≃ P.powerset := (P.powerset.equivFinOfCardEq (card_powerset P)).symm
  have h0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun i => μ (e i)) (v := fun i => c (e i))
    (fun i i' h => e.injective (Subtype.ext (Subset.antisymm (hinj _ (e i).2 _ (e i').2 h)
      (hinj _ (e i').2 _ (e i).2 h.symm)))) (fun i => by
      rw [Equiv.sum_comp e (fun I : P.powerset => c I * μ I ^ (i : ℕ)), ← hsum i i.2]
      exact (sum_coe_sort P.powerset (fun I => c I * μ I ^ (i : ℕ))))
  have h1 := congrFun h0 (e.symm ⟨∅, empty_mem_powerset P⟩)
  simp [c] at h1

end SquareNormal
