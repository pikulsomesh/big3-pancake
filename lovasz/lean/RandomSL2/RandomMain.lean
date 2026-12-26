import RandomSL2.Random

/-! Hamilton cycles for a constant number of random generators of `SL(2,p)`. -/

namespace RandGen
open Finset Matrix SimpleGraph

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Random generators.** There is an absolute constant `d₀` such that, for every `η > 0`, all
large primes `p` and all `k` with `d₀ ≤ 2k ≤ p^(1/800)`, all but a proportion `η` of the `k`-tuples
in `SL(2,p)` give a Cayley graph (of degree `2k` for tuples of large girth) with a Hamilton cycle. -/
theorem hamilton_random (hH : PublishedExpanderHamilton) (hB : PublishedFlattening)
    (hD : PublishedSubgroups) :
    ∃ d₀ : ℕ, ∀ η : ℝ, 0 < η → ∃ p₁ : ℕ, ∀ p : ℕ, ∀ _ : Fact p.Prime, p₁ ≤ p → ∀ k : ℕ,
      d₀ ≤ 2 * k → 800 * Real.log (2 * k) ≤ Real.log p →
      ((univ.filter fun x : Fin k → SL2 p => ¬ (Cay x).IsHamiltonian).card : ℝ) ≤
        η * Fintype.card (Fin k → SL2 p) := by
  obtain ⟨d₀, p₀, hmain⟩ := hamilton_of_girth hH hB hD (1 / 2) (by norm_num)
  refine ⟨max d₀ 4, fun η hη => ?_⟩
  obtain ⟨p₁, hp₁⟩ := exists_nat_ge (max 16 ((258 / η) ^ (4:ℕ)))
  refine ⟨max p₀ p₁, ?_⟩
  intro p hpF hp k hk hkp
  have := hpF
  have hpp : (p₁ : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hp
  have hp16 : (16 : ℝ) ≤ p := (le_max_left _ _).trans (hp₁.trans hpp)
  have hpη : (258 / η) ^ (4:ℕ) ≤ (p : ℝ) := (le_max_right _ _).trans (hp₁.trans hpp)
  have hp0 : (0:ℝ) < p := by linarith
  have hk4 : (4:ℝ) ≤ 2 * k := by exact_mod_cast (le_max_right _ _).trans hk
  set D := Real.log (2 * k) with hDd
  have hl4 : 3 / 4 ≤ Real.log 4 := by
    have h6 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4 by norm_num)
    norm_num at h6; linarith
  have hD1 : 3 / 4 ≤ D := hl4.trans (Real.log_le_log (by norm_num) hk4)
  have hlp : 600 ≤ Real.log p := by linarith
  have hrp : ∀ y : ℝ, (p : ℝ) ^ y = Real.exp (Real.log p * y) := fun y => Real.rpow_def_of_pos hp0 y
  have h2k : (2 * k : ℝ) = Real.exp D := (Real.exp_log (by linarith)).symm
  set M := ⌈1 / 2 * Real.log p / D⌉₊ with hM
  have hM1 : 1 / 2 * Real.log p ≤ M * D := by
    rw [← div_le_iff₀ (by linarith)]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) * D ≤ 1 / 2 * Real.log p + D := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 1 / 2 * Real.log p / D by positivity)).le
    rw [← hM] at this
    have h := mul_le_mul_of_nonneg_right this (show 0 ≤ D by linarith)
    rw [add_mul, one_mul, div_mul_cancel₀ _ (show D ≠ 0 by linarith)] at h
    exact h
  have hMl : (M : ℝ) ≤ Real.log p := by nlinarith
  have hsub : (univ.filter fun x : Fin k → SL2 p => ¬ (Cay x).IsHamiltonian).card ≤
      (univ.filter fun x : Fin k → SL2 p => ¬ Girth x M).card := by
    apply card_le_card
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, fun hg => hx.2 ?_⟩
    have := hmain p hpF ((le_max_left _ _).trans hp) k ((le_max_left _ _).trans hk)
      (by linarith) x M hg hM1
    convert this
  have hkp' : k ≤ p := by
    have h1 : (2 * k : ℝ) ≤ p := by
      rw [h2k, ← Real.exp_log hp0]; exact Real.exp_le_exp.2 (by linarith)
    have : (k : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have hc := girth_count p k M hkp'
  set N := Fintype.card (Fin k → SL2 p)
  set B := (univ.filter fun x : Fin k → SL2 p => ¬ Girth x M).card
  have hc' : (p : ℝ) * B ≤ (2 * k ^ 2 + M * (M * (2 * k) ^ M)) * N := by exact_mod_cast hc
  have e1 : ((2 * k : ℝ)) ^ M ≤ (p : ℝ) ^ ((5:ℝ) / 8) := by
    rw [h2k, ← Real.exp_nat_mul, hrp]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : (k : ℝ) ^ 2 ≤ (p : ℝ) ^ ((3:ℝ) / 4) := by
    calc (k : ℝ) ^ 2 ≤ (2 * k : ℝ) ^ 2 := by
          have : (0:ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
      _ = Real.exp (((2:ℕ):ℝ) * D) := by rw [h2k, Real.exp_nat_mul]
      _ ≤ _ := by rw [hrp]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have e3 : (M : ℝ) * M ≤ 256 * (p : ℝ) ^ ((1:ℝ) / 8) := by
    have h1 : Real.log p ≤ (p : ℝ) ^ ((1:ℝ) / 16) / (1 / 16) :=
      Real.log_le_rpow_div hp0.le (by norm_num)
    have h2 : (p : ℝ) ^ ((1:ℝ) / 8) = (p : ℝ) ^ ((1:ℝ) / 16) * (p : ℝ) ^ ((1:ℝ) / 16) := by
      rw [← Real.rpow_add hp0]; norm_num
    have h3 : (M : ℝ) ≤ 16 * (p : ℝ) ^ ((1:ℝ) / 16) := by linarith
    have h4 : (0:ℝ) ≤ M := Nat.cast_nonneg M
    rw [h2]; nlinarith
  have e4 : (2 * k ^ 2 + M * (M * (2 * k) ^ M) : ℝ) ≤ 258 * (p : ℝ) ^ ((3:ℝ) / 4) := by
    have h1 : (M : ℝ) * (M * (2 * k) ^ M) ≤
        (256 * (p : ℝ) ^ ((1:ℝ) / 8)) * (p : ℝ) ^ ((5:ℝ) / 8) := by
      rw [← mul_assoc]; exact mul_le_mul e3 e1 (by positivity) (by positivity)
    have h2 : (p : ℝ) ^ ((3:ℝ) / 4) = (p : ℝ) ^ ((1:ℝ) / 8) * (p : ℝ) ^ ((5:ℝ) / 8) := by
      rw [← Real.rpow_add hp0]; norm_num
    rw [mul_assoc, ← h2] at h1
    linarith
  have e5 : 258 * (p : ℝ) ^ ((3:ℝ) / 4) ≤ η * p := by
    have h1 : 258 / η ≤ (p : ℝ) ^ ((1:ℝ) / 4) := by
      have := Real.rpow_le_rpow (by positivity) hpη (show (0:ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4:ℕ):ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
    have h2 : (p : ℝ) = (p : ℝ) ^ ((1:ℝ) / 4) * (p : ℝ) ^ ((3:ℝ) / 4) := by
      rw [← Real.rpow_add hp0]; norm_num
    have h3 : 258 ≤ η * (p : ℝ) ^ ((1:ℝ) / 4) := by
      rw [div_le_iff₀ hη] at h1; linarith
    calc _ ≤ (η * (p : ℝ) ^ ((1:ℝ) / 4)) * (p : ℝ) ^ ((3:ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = η * p := by rw [mul_assoc, ← h2]
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have h6 : (p : ℝ) * B ≤ p * (η * N) := by
    refine hc'.trans ((mul_le_mul_of_nonneg_right (e4.trans e5) hN).trans (le_of_eq ?_)); ring
  have h7 : (B : ℝ) ≤ η * N := le_of_mul_le_mul_left h6 hp0
  have h8 : ((univ.filter fun x : Fin k → SL2 p => ¬ (Cay x).IsHamiltonian).card : ℝ) ≤ B := by
    exact_mod_cast hsub
  exact h8.trans h7

end RandGen

#print axioms RandGen.hamilton_of_girth
#print axioms RandGen.girth_count
#print axioms RandGen.hamilton_random
