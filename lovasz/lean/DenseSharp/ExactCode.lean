import DenseSharp.ExactGeg2

/-! A bound for spherical codes in `ℝ^14` with all cosines at most `0.502`
(linear programming with Gegenbauer polynomials). -/

namespace DenseSharp

open Finset

/-- the linear programming polynomial -/
noncomputable def cf (t : ℝ) : ℝ :=
  (t - 251 / 500) * (t + 1) * ((t + 2701 / 5000) * (t + 2019 / 10000) * (t - 761 / 5000)) ^ 2

lemma cf_eq (t : ℝ) : cf t =
      (441146160462497795367799/656250000000000000000000000 : ℝ) * gQ 14 0 t 1 1 +
      (789391226060206421192507/93750000000000000000000000 : ℝ) * gQ 14 1 t 1 1 +
      (417286332797538158553703/9625000000000000000000000 : ℝ) * gQ 14 2 t 1 1 +
      (40090889297084980991/275000000000000000000 : ℝ) * gQ 14 3 t 1 1 +
      (28531153825401721/88000000000000000 : ℝ) * gQ 14 4 t 1 1 +
      (3274263956977/6000000000000 : ℝ) * gQ 14 5 t 1 1 +
      (33209294453/52800000000 : ℝ) * gQ 14 6 t 1 1 +
      (1853969/3520000 : ℝ) * gQ 14 7 t 1 1 +
      (323/1408 : ℝ) * gQ 14 8 t 1 1 := by
  simp only [cf, gQ]; norm_num; ring

lemma cf_nonpos {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 251 / 500) : cf t ≤ 0 := by
  unfold cf
  have h3 : (t - 251 / 500) * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg _)

/-- **Spherical codes.** At most 3649 unit vectors in `ℝ^14` with pairwise inner products at most
`0.502`. -/
theorem code_bound (n : ℕ) (z : Fin n → Fin 14 → ℝ) (h1 : ∀ i, gdot (z i) (z i) = 1)
    (h2 : ∀ i j, i ≠ j → gdot (z i) (z j) ≤ 251 / 500) : n ≤ 3649 := by
  have hP : ∀ k ≤ 8, 0 ≤ ∑ i, ∑ j, gQ 14 k (gdot (z i) (z j)) 1 1 := fun k hk => by
    have := gPD_14 k hk n (fun _ => 1) z
    simpa only [h1, one_mul] using this
  have p1 := hP 1 (by norm_num)
  have p2 := hP 2 (by norm_num)
  have p3 := hP 3 (by norm_num)
  have p4 := hP 4 (by norm_num)
  have p5 := hP 5 (by norm_num)
  have p6 := hP 6 (by norm_num)
  have p7 := hP 7 (by norm_num)
  have p8 := hP 8 (by norm_num)
  have hlow : ∑ i, ∑ j, cf (gdot (z i) (z j)) ≥ (441146160462497795367799/656250000000000000000000000 : ℝ) * n ^ 2 := by
    simp only [cf_eq, sum_add_distrib, ← mul_sum]
    have e0 : ∀ t : ℝ, gQ 14 0 t 1 1 = 1 := fun _ => rfl
    simp only [e0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ⊢
    nlinarith [p1, p2, p3, p4, p5, p6, p7, p8]
  have hup : ∑ i, ∑ j, cf (gdot (z i) (z j)) ≤ n * cf 1 := by
    have h3 : ∀ i, ∑ j, cf (gdot (z i) (z j)) ≤ cf 1 := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i), h1 i]
      refine add_le_of_nonpos_right (sum_nonpos fun j hj => cf_nonpos ?_ (h2 i j (ne_of_mem_erase hj).symm))
      have h4 : 0 ≤ ∑ e, (z i e + z j e) ^ 2 := sum_nonneg fun e _ => sq_nonneg _
      have h5 : ∑ e, (z i e + z j e) ^ 2 =
          gdot (z i) (z i) + 2 * gdot (z i) (z j) + gdot (z j) (z j) := by
        unfold gdot; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      rw [h5, h1, h1] at h4
      linarith
    calc _ ≤ ∑ _i : Fin n, cf 1 := sum_le_sum fun i _ => h3 i
      _ = _ := by simp
  have hc1 : cf 1 = 38331613224997055283314169 / 15625000000000000000000000 := by norm_num [cf]
  rw [hc1] at hup
  by_contra hn
  have h6 : (3650 : ℝ) ≤ n := by exact_mod_cast (not_le.1 hn)
  nlinarith

end DenseSharp
