import Explicit.Faces

/-! Lemma 16: an even element of `Δ` that commutes with `τ = abac` is a power of `τ`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Tiling

open Tits

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}

/-- determinant of three vectors -/
def vol (x y z : V) : ℝ := x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

variable {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "a" => cs.simple 0
local notation "b" => cs.simple 1
local notation "c" => cs.simple 2

lemma vol_ρ (χ : W →* ℤˣ) (hχ : ∀ i, χ (cs.simple i) = -1) (g : W) (x y z : V) :
    vol (ρ cs g x) (ρ cs g y) (ρ cs g z) = ((χ g : ℤ) : ℝ) * vol x y z := by
  induction g using cs.simple_induction_left with
  | one => simp [ρ_one]
  | mul_simple_left g i ih =>
    have key : ∀ x y z : V, vol (ρ cs (cs.simple i) x) (ρ cs (cs.simple i) y) (ρ cs (cs.simple i) z) =
        - vol x y z := by
      intro x y z
      fin_cases i
      · change vol (ρ cs a x) (ρ cs a y) (ρ cs a z) = _
        rw [ρa, ρa, ρa]; simp [vol]; ring
      · change vol (ρ cs b x) (ρ cs b y) (ρ cs b z) = _
        rw [ρb, ρb, ρb]; simp [vol]; ring
      · change vol (ρ cs c x) (ρ cs c y) (ρ cs c z) = _
        rw [ρc, ρc, ρc]; simp [vol]; ring
    rw [ρ_mul, ρ_mul, ρ_mul, key, ih, map_mul, hχ]; push_cast; ring

lemma nondeg {X : V} (h : ∀ Y, BB hl hm X Y = 0) : X = 0 := by
  have h0 : X 0 = 0 := by
    have := h (q l m)
    rw [show BB hl hm _ _ = _ from B_symm _ _, show B _ _ _ = _ from Bq _] at this
    have hk := kap_pos hl hm
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have h1 := h (e 1)
  have h2 := h (e 2)
  rw [Be1, h0] at h1
  rw [Be2, h0] at h2
  have hg := gden hm
  have h3 : (1 - gam m ^ 2) * X 1 = 0 := by linear_combination h1 + gam m * h2
  have h4 : X 1 = 0 := (mul_eq_zero.1 h3).resolve_left hg.ne'
  rw [h4] at h2
  ext i; fin_cases i
  · exact h0
  · exact h4
  · change X 2 = 0; linarith

lemma v_null : BB hl hm (v1 l m) (v1 l m) = 0 ∧ BB hl hm (v2 l m) (v2 l m) = 0 ∧
    BB hl hm (v1 l m) (v2 l m) = -(2 * eta l m) := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have hz := zet_eq hl hm
  have hi := zet_inv hl hm
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [show BB hl hm (v1 l m) (v1 l m) = _ from Bv _ _, Bsr, Be2]
    simp [v1, gam_om l m]; linarith
  · conv_lhs => rw [show BB hl hm (v2 l m) (v2 l m) = _ from Bv _ _, Bsr, Be2]
    simp [v2, gam_om l m]; field_simp; linarith
  · conv_lhs => rw [show BB hl hm (v1 l m) (v2 l m) = _ from Bv _ _, Bsr, Be2]
    simp only [v1, gam_om l m, eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : zet l m * (zet l m)⁻¹ = 1 := mul_inv_cancel₀ h0
    linear_combination this - om l m * hi

/-- the part of `q` that `τ` does not move -/
noncomputable def n0 (l m : ℕ) : V := q l m - (kap l m / (2 * eta l m)) • (v1 l m + v2 l m)

lemma B_n0 : BB hl hm (n0 l m) (v1 l m) = 0 ∧ BB hl hm (n0 l m) (v2 l m) = 0 := by
  obtain ⟨h1, h2, h3⟩ := v_null (hl := hl) (hm := hm)
  have h4 : BB hl hm (v2 l m) (v1 l m) = -(2 * eta l m) := (B_symm _ _).trans h3
  have he := (eta_pos hl hm).ne'
  have q1 : BB hl hm (q l m) (v1 l m) = -kap l m := by rw [Bq]; simp [v1]
  have q2 : BB hl hm (q l m) (v2 l m) = -kap l m := by rw [Bq]; simp [v2]
  simp only [BB] at *
  constructor
  · rw [n0, B_sub, B_smul, B_add, q1, h1, h4]; field_simp; ring
  · rw [n0, B_sub, B_smul, B_add, q2, h2, h3]; field_simp; ring

lemma B_sr_e2 {X : V} (h1 : BB hl hm X (v1 l m) = 0) (h2 : BB hl hm X (v2 l m) = 0) :
    BB hl hm X sr = 0 ∧ BB hl hm X (e 2) = 0 := by
  have hz := zet_gt hl hm
  have h6 : (zet l m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  rw [v1, Bv] at h1
  rw [v2, Bv] at h2
  have : BB hl hm X (e 2) = 0 := by
    have : (zet l m - (zet l m)⁻¹) * BB hl hm X (e 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  rw [this] at h1
  exact ⟨by linarith, this⟩

/-- How an even element that commutes with `τ` acts. -/
lemma act (χ : W →* ℤˣ) (hχ : ∀ i, χ (cs.simple i) = -1) {p : W} (hp : χ p = 1)
    (hc : p * tau cs = tau cs * p) : ∃ k : ℝ, 0 < k ∧ ρ cs p (v1 l m) = k • v1 l m ∧
      ρ cs p (v2 l m) = k⁻¹ • v2 l m ∧ ρ cs p (n0 l m) = n0 l m := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have hz := zet_gt hl hm
  have he := eta_pos hl hm
  have hz2 : 1 < zet l m ^ 2 := by nlinarith
  have hzi : (zet l m ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz2
  have hzp : 0 < (zet l m ^ 2)⁻¹ := by positivity
  obtain ⟨n1, n2, n3⟩ := v_null (hl := hl) (hm := hm)
  have n3' : BB hl hm (v2 l m) (v1 l m) = -(2 * eta l m) := (B_symm _ _).trans n3
  have com : ∀ X, ρ cs (tau cs) (ρ cs p X) = ρ cs p (ρ cs (tau cs) X) := fun X => by
    rw [← ρ_mul, ← ρ_mul, hc]
  -- the first null vector
  have f1 : ∃ k : ℝ, ρ cs p (v1 l m) = k • v1 l m := by
    set Y := ρ cs p (v1 l m) with hY
    have hτ : ρ cs (tau cs) Y = (zet l m ^ 2)⁻¹ • Y := by rw [hY, com, tau_v1, map_smul]
    have y1 : p1 hl hm Y = 0 := by
      have := p1_tau cs Y
      rw [hτ] at this
      simp only [p1, BB, B_smul] at this ⊢
      have h' : (zet l m ^ 2 - (zet l m ^ 2)⁻¹) * B (triM l m hl hm) Y (v1 l m) = 0 := by linarith
      rw [(mul_eq_zero.1 h').resolve_left (by linarith), neg_zero]
    refine ⟨p2 hl hm Y / (2 * eta l m), sub_eq_zero.1 (nondeg (hl := hl) (hm := hm) fun R => ?_)⟩
    have r1 := rst_tau cs Y R
    rw [hτ] at r1
    have r2 : rst hl hm ((zet l m ^ 2)⁻¹ • Y) R = (zet l m ^ 2)⁻¹ * rst hl hm Y R := by
      simp only [rst, p1, p2, BB, B_smul]; ring
    rw [r2] at r1
    have r3 : rst hl hm Y R = 0 := by
      have : (1 - (zet l m ^ 2)⁻¹) * rst hl hm Y R = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have r4 : BB hl hm (v1 l m) R = - p1 hl hm R := by simp only [p1, neg_neg]; exact B_symm _ _
    unfold rst at r3
    rw [y1] at r3
    simp only [BB] at r3 r4 ⊢
    rw [B_sub, B_smul, r4]; field_simp at r3 ⊢; linarith
  have f2 : ∃ k : ℝ, ρ cs p (v2 l m) = k • v2 l m := by
    set Y := ρ cs p (v2 l m) with hY
    have hτ : ρ cs (tau cs) Y = (zet l m ^ 2) • Y := by rw [hY, com, tau_v2, map_smul]
    have y1 : p2 hl hm Y = 0 := by
      have := p2_tau cs Y
      rw [hτ] at this
      simp only [p2, BB, B_smul] at this ⊢
      have h' : (zet l m ^ 2 - (zet l m ^ 2)⁻¹) * B (triM l m hl hm) Y (v2 l m) = 0 := by linarith
      rw [(mul_eq_zero.1 h').resolve_left (by linarith), neg_zero]
    refine ⟨p1 hl hm Y / (2 * eta l m), sub_eq_zero.1 (nondeg (hl := hl) (hm := hm) fun R => ?_)⟩
    have r1 := rst_tau cs Y R
    rw [hτ] at r1
    have r2 : rst hl hm ((zet l m ^ 2) • Y) R = (zet l m ^ 2) * rst hl hm Y R := by
      simp only [rst, p1, p2, BB, B_smul]; ring
    rw [r2] at r1
    have r3 : rst hl hm Y R = 0 := by
      have : (1 - (zet l m ^ 2)) * rst hl hm Y R = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have r4 : BB hl hm (v2 l m) R = - p2 hl hm R := by simp only [p2, neg_neg]; exact B_symm _ _
    unfold rst at r3
    rw [y1] at r3
    simp only [BB] at r3 r4 ⊢
    rw [B_sub, B_smul, r4]; field_simp at r3 ⊢; linarith
  obtain ⟨k, hk⟩ := f1
  obtain ⟨k', hk'⟩ := f2
  have hkk : k * k' = 1 := by
    have := B_ρ cs p (v1 l m) (v2 l m)
    rw [hk, hk', B_smul, B_smul', show B _ (v1 l m) (v2 l m) = _ from n3] at this
    have h' : (k * k' - 1) * (2 * eta l m) = 0 := by linarith
    have := (mul_eq_zero.1 h').resolve_right (by positivity)
    linarith
  have hk0 : 0 < k := by
    have uu : BB hl hm (ρ cs p⁻¹ (q l m)) (ρ cs p⁻¹ (q l m)) < 0 := by
      rw [BB, B_ρ, show B _ _ _ = _ from Bq _]; simp [q]; exact kap_pos hl hm
    have := cone n1.le (by simp [v1]) uu (lt_of_lt_of_le one_pos (ht_ge cs p⁻¹))
    rw [BB, ← B_ρ_left, hk, B_smul, B_symm, show B _ _ _ = _ from Bq _] at this
    simp only [v1, Matrix.cons_val_zero, mul_one] at this
    have hkp := kap_pos hl hm
    nlinarith
  have hki : k' = k⁻¹ := by field_simp; linarith
  refine ⟨k, hk0, hk, hki ▸ hk', ?_⟩
  -- the third vector
  set N := ρ cs p (n0 l m) with hN
  obtain ⟨m1, m2⟩ := B_n0 (hl := hl) (hm := hm)
  have N1 : BB hl hm N (v1 l m) = 0 := by
    have := B_ρ cs p (n0 l m) (v1 l m)
    rw [hk, B_smul', show B _ (n0 l m) (v1 l m) = 0 from m1] at this
    exact (mul_eq_zero.1 this).resolve_left hk0.ne'
  have N2 : BB hl hm N (v2 l m) = 0 := by
    have := B_ρ cs p (n0 l m) (v2 l m)
    rw [hk', B_smul', show B _ (n0 l m) (v2 l m) = 0 from m2] at this
    exact (mul_eq_zero.1 this).resolve_left (by rw [hki]; positivity)
  have hv := vol_ρ cs χ hχ p (v1 l m) (v2 l m) (n0 l m)
  rw [hp, hk, hk', ← hN] at hv
  have hv' : (k * k') * vol (v1 l m) (v2 l m) N = vol (v1 l m) (v2 l m) (n0 l m) := by
    have e1 : ((((1 : ℤˣ) : ℤ)) : ℝ) = 1 := by norm_num
    rw [e1, one_mul] at hv
    rw [← hv]; simp only [vol, Pi.smul_apply, smul_eq_mul]; ring
  rw [hkk, one_mul] at hv'
  set X := N - n0 l m with hX
  have X1 : BB hl hm X (v1 l m) = 0 := by
    simp only [BB] at N1 m1 ⊢; rw [hX, B_sub, N1, m1, sub_zero]
  have X2 : BB hl hm X (v2 l m) = 0 := by
    simp only [BB] at N2 m2 ⊢; rw [hX, B_sub, N2, m2, sub_zero]
  obtain ⟨X3, X4⟩ := B_sr_e2 X1 X2
  have hzz : (zet l m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have X5 : X 0 = X 1 := by
    simp only [vol, v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv'
    have h' : (zet l m - (zet l m)⁻¹) * (X 0 - X 1) = 0 := by
      rw [hX]; simp only [Pi.sub_apply]; linear_combination -hv'
    have := (mul_eq_zero.1 h').resolve_left (by linarith)
    linarith
  rw [Bsr, X5] at X3
  rw [Be2, X5, gam_om l m] at X4
  have ho := om_gt hl hm
  have X6 : X 1 = 0 := by
    have h' : (om l m ^ 2 - 1) * X 1 = 0 := by linear_combination -X3 - om l m * X4
    exact (mul_eq_zero.1 h').resolve_left (by nlinarith)
  have X7 : X 2 = 0 := by rw [X6] at X4; linarith
  refine sub_eq_zero.1 ?_
  rw [← hX]
  ext i; fin_cases i
  exacts [X5.trans X6, X6, X7]

/-- **Lemma 16.** -/
theorem commute_tau (χ : W →* ℤˣ) (hχ : ∀ i, χ (cs.simple i) = -1) {p : W} (hp : χ p = 1)
    (hc : p * tau cs = tau cs * p) : ∃ n : ℤ, p = tau cs ^ n := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have hz := zet_gt hl hm
  have he := eta_pos hl hm
  have hkp := kap_pos hl hm
  have hz2 : 1 < zet l m ^ 2 := by nlinarith
  obtain ⟨k, hk, hk1, _, _⟩ := act cs χ hχ hp hc
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hk hz2
  set p' := tau cs ^ n * p with hp'
  have χt : χ (tau cs) = 1 := by simp [tau, hχ]
  have hχ' : χ p' = 1 := by rw [hp', map_mul, map_zpow, χt, one_zpow, hp, one_mul]
  have hc' : p' * tau cs = tau cs * p' := by
    rw [hp', mul_assoc, hc, ← mul_assoc, ← mul_assoc, ← zpow_add_one, ← zpow_one_add, add_comm]
  obtain ⟨k', hk', e1, e2, e3⟩ := act cs χ hχ hχ' hc'
  have hkk : k' = k * ((zet l m ^ 2) ^ n)⁻¹ := by
    have h2 : ∀ (n : ℤ), ρ cs (tau cs ^ n) (v1 l m) = ((zet l m ^ 2) ^ n)⁻¹ • v1 l m := by
      intro n
      induction n using Int.induction_on with
      | zero => simp [ρ_one]
      | succ n ih =>
        rw [zpow_add_one, ρ_mul, tau_v1, map_smul, ih, smul_smul, zpow_add_one₀ (by positivity), mul_inv,
          mul_comm]
      | pred n ih =>
        have : ρ cs (tau cs ^ (-(n : ℤ) - 1)) (v1 l m) =
            (zet l m ^ 2) • ρ cs (tau cs ^ (-(n : ℤ) - 1)) (ρ cs (tau cs) (v1 l m)) := by
          rw [tau_v1, map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        rw [this, ← ρ_mul, ← zpow_add_one, sub_add_cancel, ih, smul_smul, zpow_sub_one₀ (by positivity),
          mul_inv, inv_inv, mul_comm]
    have h1 := e1
    rw [hp', ρ_mul, hk1, map_smul, h2, smul_smul] at h1
    have := congrFun h1 0
    simpa [v1] using this.symm
  have hzn : 0 < (zet l m ^ 2) ^ n := by positivity
  have k1 : 1 ≤ k' := by
    rw [hkk, ← div_eq_mul_inv, le_div_iff₀ hzn, one_mul]; exact hn1
  have k2 : k' < zet l m ^ 2 := by
    rw [hkk, ← div_eq_mul_inv, div_lt_iff₀ hzn, mul_comm, ← zpow_add_one₀ (by positivity)]; exact hn2
  have hq : (q l m : V) = (kap l m / (2 * eta l m)) • (v1 l m + v2 l m) + n0 l m := by
    rw [n0]; module
  have hht : ht cs p' = 1 + kap l m / (2 * eta l m) * (k' + k'⁻¹ - 2) := by
    unfold ht
    rw [hq, map_add, map_smul, map_add, e1, e2, e3]
    simp [v1, v2, n0, q]; ring
  have hco : 0 < kap l m / (2 * eta l m) := by positivity
  have hD : p' ∈ D cs := by
    by_contra hcon
    have h1 := ht_ge' cs p' hcon
    have h2 : k' + k'⁻¹ - 2 < 4 * eta l m := by
      rw [eta_eq hl hm]
      have : zet l m ^ 2 + (zet l m ^ 2)⁻¹ - (k' + k'⁻¹) =
          (zet l m ^ 2 - k') * (1 - (zet l m ^ 2)⁻¹ * k'⁻¹) := by field_simp; ring
      have h3 : (zet l m ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz2
      have h4 : k'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ k1
      have h5 : 0 < k'⁻¹ := by positivity
      have h6 : (zet l m ^ 2)⁻¹ * k'⁻¹ < 1 := by nlinarith
      nlinarith [mul_pos (sub_pos.2 k2) (sub_pos.2 h6)]
    have h3 := mul_lt_mul_of_pos_left h2 hco
    have h4 : kap l m / (2 * eta l m) * (4 * eta l m) = 2 * kap l m := by field_simp; ring
    linarith
  have hk1' : k' = 1 := by
    have h1 := ht_mul_D cs 1 hD
    rw [one_mul, ht_one, hht] at h1
    have h2 : kap l m / (2 * eta l m) * (k' + k'⁻¹ - 2) = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left hco.ne'
    field_simp at h3
    nlinarith
  rw [hk1', one_smul] at e1
  rw [hk1', inv_one, one_smul] at e2
  have h1 : p' = 1 := by
    have hzz : (zet l m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
    have hd : zet l m - (zet l m)⁻¹ ≠ 0 := by linarith
    have t2 : ρ cs p' (e 2) = e 2 := by
      have : (e 2 : V) = (zet l m - (zet l m)⁻¹)⁻¹ • (v1 l m - v2 l m) := by
        rw [eq_inv_smul_iff₀ hd]; ext i; fin_cases i <;> simp [v1, v2, e]
      rw [this, map_smul, map_sub, e1, e2]
    have hmu := mu_gt hl hm
    have hs : (v1 l m : V) = e 0 + e 1 + zet l m • e 2 := by
      ext i; fin_cases i <;> simp [v1, e]
    have hq' : (q l m : V) = e 0 + mu l m • e 1 + nu l m • e 2 := by
      ext i; fin_cases i <;> simp [q, e]
    have t1 : ρ cs p' (e 1) = e 1 := by
      have : (e 1 : V) = (mu l m - 1)⁻¹ • (q l m - v1 l m - (nu l m - zet l m) • e 2) := by
        rw [eq_inv_smul_iff₀ (by linarith), hq', hs]; module
      rw [this, map_smul, map_sub, map_sub, map_smul, D_fix cs hD, e1, t2]
    have t0 : ρ cs p' (e 0) = e 0 := by
      have : (e 0 : V) = v1 l m - e 1 - zet l m • e 2 := by rw [hs]; module
      rw [this, map_sub, map_sub, map_smul, e1, t1, t2]
    exact faithful cs fun i => by fin_cases i <;> [exact t0; exact t1; exact t2]
  refine ⟨-n, ?_⟩
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_right (hp' ▸ h1)

end Tiling
