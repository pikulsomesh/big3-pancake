import NoShort.Central
import NoShort.Transfer

/-! The loop `(abac)ⁿ` in the triangle group, without hyperbolic geometry.

The points `xₙ = τⁿD` and `yₙ = τⁿaD` of the loop are compared through the heights `hw w g`, the
first coordinate of `g⁻¹ w` for a vector `w` of the cone. Along the loop each height increases once
it has started to increase (`up`). -/

open Real

namespace NoShort

section
variable {m l : ℕ} (d : Data m l) (hm : 5 ≤ m) (hl : 4 ≤ l)

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l
local notation "τ" => tau m l
local notation "DT" => Subgroup.closure {tb m l, tc m l}
local notation "ET" => Subgroup.closure {ta m l, tc m l}

/-- The height of `g` seen from `w`. -/
noncomputable def hw (w : W) (g : Tri m l) : ℝ :=
  (rl d (by omega) hl g⁻¹ w).1

lemma hw_left (w : W) (g₀ g : Tri m l) : hw d hm hl w (g₀ * g) = hw d hm hl (rl d (by omega) hl g₀⁻¹ w) g := by
  rw [hw, mul_inv_rev, map_mul]; rfl

lemma hw_s (w : W) (g s : Tri m l) (hs : s * s = 1) :
    hw d hm hl w (g * s) = (rl d (by omega) hl s (rl d (by omega) hl g⁻¹ w)).1 := by
  rw [hw, mul_inv_rev, inv_eq_of_mul_eq_one_left hs, map_mul]; rfl

lemma hw_b (w : W) (g : Tri m l) : hw d hm hl w (g * b') = hw d hm hl w g := by
  rw [hw_s d hm hl w g _ tb2, rl_b]; exact d.h_b _
lemma hw_c (w : W) (g : Tri m l) : hw d hm hl w (g * c') = hw d hm hl w g := by
  rw [hw_s d hm hl w g _ tc2, rl_c]; exact Data.h_c _

lemma hw_D (w : W) (g : Tri m l) {δ : Tri m l} (hδ : δ ∈ DT) : hw d hm hl w (g * δ) = hw d hm hl w g := by
  induction hδ using Subgroup.closure_induction generalizing g with
  | mem s hs => rcases hs with rfl | rfl; exacts [hw_b d hm hl w g, hw_c d hm hl w g]
  | one => rw [mul_one]
  | mul x y _ _ hx hy => rw [← mul_assoc, hy, hx]
  | inv x _ hx => rw [← hx (g * x⁻¹), inv_mul_cancel_right]

/-- Points are equal. -/
def SP (z z' : Tri m l) : Prop := z⁻¹ * z' ∈ DT

lemma SP.symm {z z' : Tri m l} (h : SP z z') : SP z' z := by
  have := Subgroup.inv_mem _ h; rwa [mul_inv_rev, inv_inv] at this
lemma SP.trans {z z' z'' : Tri m l} (h : SP z z') (h' : SP z' z'') : SP z z'' := by
  have := Subgroup.mul_mem _ h h'
  rwa [mul_assoc, mul_inv_cancel_left] at this
lemma SP.left {z z' : Tri m l} (h : SP z z') (g : Tri m l) : SP (g * z) (g * z') := by
  unfold SP at *; rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
lemma SP.of_mul (z : Tri m l) {δ : Tri m l} (h : δ ∈ DT) : SP z (z * δ) := by
  unfold SP; rwa [inv_mul_cancel_left]
lemma SP.refl (z : Tri m l) : SP z z := by unfold SP; rw [inv_mul_cancel]; exact Subgroup.one_mem _

lemma hw_SP (w : W) {z z' : Tri m l} (h : SP z z') : hw d hm hl w z = hw d hm hl w z' := by
  rw [show z' = z * (z⁻¹ * z') by group, hw_D d hm hl w z h]

lemma bD : b' ∈ DT := Subgroup.subset_closure (by simp)
lemma cD : c' ∈ DT := Subgroup.subset_closure (by simp)
lemma aE : a' ∈ ET := Subgroup.subset_closure (by simp)
lemma cE : c' ∈ ET := Subgroup.subset_closure (by simp)

/-- Among the `m` elements `g (bc)ⁱ a` at most one is not higher than `g`. -/
lemma hw_near {w : W} (hw0 : Data.InCone w) (g : Tri m l) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h1 : hw d hm hl w (g * (b' * c') ^ i * a') ≤ hw d hm hl w g)
    (h2 : hw d hm hl w (g * (b' * c') ^ j * a') ≤ hw d hm hl w g) : i = j := by
  have hm3 : 3 ≤ m := by omega
  set v := rl d hm3 hl g⁻¹ w with hv
  let y : ℕ → W := fun i => rl d hm3 hl ((b' * c') ^ i)⁻¹ v
  have hy : ∀ i, rho d hm3 hl ((b' * c') ^ i) (y i) = v := fun i => by
    rw [← rl_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hy1 : ∀ i, (y i).1 = v.1 := fun i => by rw [← (rho_bc d hm3 hl i (y i)).2, hy]
  have hy2 : ∀ i, d.ζ ^ i * Data.u (y i) = Data.u v := fun i => by
    rw [← (rho_bc d hm3 hl i (y i)).1, hy]
  have hy3 : ∀ i, hw d hm hl w (g * (b' * c') ^ i * a') = (R d.na (y i)).1 := fun i => by
    rw [hw_s d hm hl w _ _ ta2, rl_a, mul_inv_rev, map_mul]; rfl
  rw [hy3] at h1 h2
  exact d.near_core hm3 (rl_cone d hm3 hl g⁻¹ w hw0) hi hj (hy1 i) (hy1 j) (hy2 i) (hy2 j) h1 h2

include hm in
lemma cb_pow : c' * b' = (b' * c') ^ (m - 1) := by
  have h : (b' * c') ^ (m - 1) * (b' * c') = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]; exact tbc
  rw [eq_inv_of_mul_eq_one_left h, mul_inv_rev, c_inv, inv_eq_of_mul_eq_one_left tb2]

include hm in
/-- `x - S > 0`. -/
lemma xS : 0 < d.x - d.S := by
  have h1 := d.hSC; have h2 := d.hx; have h3 := d.S0; have h4 := d.C0; have h5 := d.q0
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have h8 : √2 / 2 ≤ d.C := by
    rw [d.hC, ← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith))
  have h9 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h10 : (√2 / 2) ^ 2 ≤ d.C ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
  have h11 : 0 < (d.x - d.S) * d.S := by nlinarith [mul_pos h5 h4]
  exact (pos_iff_pos_of_mul_pos h11).2 h3

/-- `xᵢ₋₁` lower and `yᵢ₋₁` lower. The next points are higher. Case `x`. -/
lemma step_xy {w : W} (hw0 : Data.InCone w) (g : Tri m l)
    (h : hw d hm hl w (g * c' * b' * a') ≤ hw d hm hl w g) :
    hw d hm hl w g < hw d hm hl w (g * a') := by
  by_contra h1
  push Not at h1
  have := hw_near d hm hl hw0 g (i := 0) (j := m - 1) (by omega) (by omega) (by simpa using h1)
    (by rw [← cb_pow hm, ← mul_assoc]; exact h)
  omega

/-- Case `y`. -/
lemma step_yx {w : W} (hw0 : Data.InCone w) (g : Tri m l)
    (h : hw d hm hl w (g * c' * a') ≤ hw d hm hl w g) :
    hw d hm hl w g < hw d hm hl w (g * b' * a') := by
  by_contra h1
  push Not at h1
  have := hw_near d hm hl hw0 (g * c') (i := 0) (j := m - 1) (by omega) (by omega)
    (by rw [hw_c]; simpa using h)
    (by rw [hw_c, ← cb_pow hm, ← mul_assoc, mul_assoc g, tc2, mul_one]; exact h1)
  omega

/-- The straight step. -/
lemma step_xx {w : W} (hw0 : Data.InCone w) (g : Tri m l)
    (h : hw d hm hl w (g * c' * b' * a') ≤ hw d hm hl w g) :
    hw d hm hl w g < hw d hm hl w (g * b' * a') := by
  by_contra h1
  push Not at h1
  have hm3 : 3 ≤ m := by omega
  have h2 := step_xy d hm hl hw0 g h
  have h3 : hw d hm hl w g < hw d hm hl w (g * c' * a') := by
    by_contra h3; push Not at h3; exact absurd (step_yx d hm hl hw0 g h3) (not_lt.2 h1)
  set v := rl d hm3 hl g⁻¹ w with hv
  have hg : hw d hm hl w g = v.1 := rfl
  have hv0 := (rl_cone d hm3 hl g⁻¹ w hw0).1
  have ea : ∀ g', hw d hm hl w (g' * a') = (R d.na (rl d hm3 hl g'⁻¹ w)).1 := fun g' => by
    rw [hw_s d hm hl w _ _ ta2, rl_a]
  have eb : ∀ g', rl d hm3 hl (g' * b')⁻¹ w = R d.nb (rl d hm3 hl g'⁻¹ w) := fun g' => by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left tb2, map_mul, Module.End.mul_apply, rl_b]
  have ec : ∀ g', rl d hm3 hl (g' * c')⁻¹ w = R Data.nc (rl d hm3 hl g'⁻¹ w) := fun g' => by
    rw [mul_inv_rev, c_inv, map_mul, Module.End.mul_apply, rl_c]
  rw [ea, eb, ec, hg, ← hv] at h
  rw [ea, eb, hg, ← hv] at h1
  rw [ea, hg, ← hv] at h2
  rw [ea, ec, hg, ← hv] at h3
  have hn := d.n0
  have key : ∀ z : W, (R d.na z).1 = z.1 - 2 * B z d.na * d.n₀ := fun z => by
    simp [R, Data.na]
  have hx := d.hx
  have t1 : B (R d.nb v) d.na = -v.1 * d.n₀ + v.2.1 * (d.x - d.S) + v.2.2 * (d.q + d.C) := by
    simp only [R, B, Data.na, Data.nb, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (2 * (v.2.2 * d.C - v.2.1 * d.S)) * hx
  have t2 : B (R d.nb (R Data.nc v)) d.na = -v.1 * d.n₀ + v.2.1 * (d.x - d.S) - v.2.2 * (d.q + d.C) := by
    simp only [R, B, Data.na, Data.nb, Data.nc, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (2 * (-v.2.2 * d.C - v.2.1 * d.S)) * hx
  have t3 : B v d.na = -v.1 * d.n₀ + v.2.1 * d.x + v.2.2 * d.q := by simp [B, Data.na]
  have t4 : B (R Data.nc v) d.na = -v.1 * d.n₀ + v.2.1 * d.x - v.2.2 * d.q := by
    simp [R, B, Data.na, Data.nc]; ring
  rw [key, t1, (d.h_b v)] at h1
  rw [key, t2, d.h_b, Data.h_c] at h
  rw [key, t3] at h2
  rw [key, t4, Data.h_c] at h3
  have s1 : 0 ≤ -v.1 * d.n₀ + v.2.1 * (d.x - d.S) + v.2.2 * (d.q + d.C) := by
    by_contra h5; push Not at h5; nlinarith
  have s2 : 0 ≤ -v.1 * d.n₀ + v.2.1 * (d.x - d.S) - v.2.2 * (d.q + d.C) := by
    by_contra h5; push Not at h5; nlinarith
  have s3 : -v.1 * d.n₀ + v.2.1 * d.x + v.2.2 * d.q < 0 := by
    by_contra h5; push Not at h5; nlinarith [mul_nonneg h5 hn.le]
  have s4 : -v.1 * d.n₀ + v.2.1 * d.x - v.2.2 * d.q < 0 := by
    by_contra h5; push Not at h5; nlinarith [mul_nonneg h5 hn.le]
  have s5 : 0 < v.1 * d.n₀ := mul_pos hv0 hn
  have hxS := xS d hm
  have s6 : 0 < v.2.1 := (pos_iff_pos_of_mul_pos (b := d.x - d.S) (by linarith)).2 hxS
  have hS := mul_pos s6 d.S0
  nlinarith

/-! ### The points of the loop -/

lemma tau_next (g : Tri m l) : SP (g * τ) (g * b' * a') := by
  have h3 : a' * b' * a' = b' * a' * b' := by
    have h1 : (a' * b' * a') * (b' * a' * b') = 1 := by
      have := tab (m := m) (l := l); simpa [pow_succ, mul_assoc] using this
    rw [eq_inv_of_mul_eq_one_left h1]
    simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left ta2, inv_eq_of_mul_eq_one_left tb2, mul_assoc]
  rw [tau, h3]
  have : g * b' * a' = g * (b' * a' * b' * c') * (c' * b') := by
    simp only [mul_assoc]; rw [← mul_assoc c' c', tc2, one_mul, tb2, mul_one]
  rw [this]
  exact SP.of_mul _ (Subgroup.mul_mem _ cD bD)

lemma braid : a' * b' * a' = b' * a' * b' := by
  have h1 : (a' * b' * a') * (b' * a' * b') = 1 := by
    have := tab (m := m) (l := l); simpa [pow_succ, mul_assoc] using this
  rw [eq_inv_of_mul_eq_one_left h1]
  simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left ta2, inv_eq_of_mul_eq_one_left tb2, mul_assoc]

lemma tau_prev (g : Tri m l) : SP (g * τ⁻¹) (g * c' * b' * a') := by
  rw [tau_inv, braid]
  have : g * (c' * (b' * a' * b')) = g * c' * b' * a' * b' := by simp only [mul_assoc]
  rw [this]
  exact (SP.of_mul _ bD).symm

lemma tau_c : τ * c' = a' * b' * a' := by rw [tau, mul_assoc _ c' c', tc2, mul_one]

/-- The neighbour before and the two after. -/
lemma up_step {w : W} (hw0 : Data.InCone w) (g : Tri m l)
    (h : hw d hm hl w g ≤ hw d hm hl w (g * τ)) :
    hw d hm hl w (g * τ) < hw d hm hl w (g * τ * τ) ∧ hw d hm hl w (g * τ) < hw d hm hl w (g * τ * a') := by
  have h1 : hw d hm hl w (g * τ * c' * b' * a') ≤ hw d hm hl w (g * τ) := by
    rwa [← hw_SP d hm hl w (tau_prev (g * τ)), mul_inv_cancel_right]
  exact ⟨by rw [hw_SP d hm hl w (tau_next (g * τ))]; exact step_xx d hm hl hw0 _ h1,
    step_xy d hm hl hw0 _ h1⟩

/-- **Heights increase along the loop** once they have started to. -/
lemma up {w : W} (hw0 : Data.InCone w) (k : ℕ) (h : hw d hm hl w (τ ^ k) ≤ hw d hm hl w (τ ^ (k + 1))) (j : ℕ) :
    hw d hm hl w (τ ^ (k + j)) ≤ hw d hm hl w (τ ^ (k + j + 1)) ∧
    hw d hm hl w (τ ^ (k + 1)) ≤ hw d hm hl w (τ ^ (k + 1 + j)) ∧
    (0 < j → hw d hm hl w (τ ^ (k + 1)) < hw d hm hl w (τ ^ (k + 1 + j))) ∧
    hw d hm hl w (τ ^ (k + 1)) < hw d hm hl w (τ ^ (k + 1 + j) * a') := by
  induction j with
  | zero =>
    have := up_step d hm hl hw0 (τ ^ k) (by rwa [← pow_succ])
    rw [← pow_succ] at this
    exact ⟨h, le_rfl, by simp, this.2⟩
  | succ j ih =>
    obtain ⟨h1, h2, -, -⟩ := ih
    have h3 := up_step d hm hl hw0 (τ ^ (k + j)) (by rwa [← pow_succ])
    rw [← pow_succ, ← pow_succ] at h3
    have h4 := up_step d hm hl hw0 (τ ^ (k + j + 1)) (by rw [← pow_succ]; exact h3.1.le)
    rw [← pow_succ] at h4
    rw [show k + 1 + j = k + j + 1 by ring] at h2
    have h5 := h2.trans_lt h3.1
    refine ⟨h3.1.le, ?_, fun _ => ?_, ?_⟩ <;> rw [show k + 1 + (j + 1) = k + j + 1 + 1 by ring]
    exacts [h5.le, h5, h5.trans h4.2]

/-- The start from `y₀`. -/
lemma up_y {w : W} (hw0 : Data.InCone w) (h : hw d hm hl w a' ≤ hw d hm hl w τ) :
    hw d hm hl w (τ ^ 1) ≤ hw d hm hl w (τ ^ (1 + 1)) := by
  have h1 : hw d hm hl w (τ * c' * a') ≤ hw d hm hl w τ := by
    rwa [tau_c, mul_assoc _ a' a', ta2, mul_one, hw_b]
  have := step_yx d hm hl hw0 τ h1
  rw [← hw_SP d hm hl w (tau_next τ)] at this
  rw [pow_one, pow_succ, pow_one]; exact this.le

lemma c_zpow (n : ℤ) : c' * τ ^ n = τ ^ (-n) * c' := by
  have h : c' * τ * c'⁻¹ = τ⁻¹ := by rw [c_tau, mul_inv_cancel_right]
  have h1 := conj_zpow (i := n) (a := c') (b := τ)
  rw [h, inv_zpow, ← zpow_neg] at h1
  rw [h1, inv_mul_cancel_right]

lemma c_y (n : ℤ) : SP (c' * (τ ^ n * a')) (τ ^ (-n - 1) * a') := by
  have : c' * (τ ^ n * a') = τ ^ (-n - 1) * a' * b' := by
    rw [← mul_assoc, c_zpow, show -n = (-n - 1) + 1 by ring, zpow_add_one, mul_assoc _ τ c', tau_c]
    simp only [mul_assoc, ta2, mul_one]; rw [show -n - 1 + 1 - 1 = -n - 1 by ring]
  rw [this]; exact (SP.of_mul _ bD).symm

lemma c_x (n : ℤ) : SP (c' * τ ^ n) (τ ^ (-n)) := by
  rw [c_zpow]; exact (SP.of_mul _ cD).symm

include d hm hl in
lemma aD {δ : Tri m l} (hδ : δ ∈ DT) (h : a' * δ * a' ∈ DT) : δ = 1 :=
  (tri_geo d (by omega) hl).aDa δ hδ h

include d hm hl in
lemma a_nD : a' ∉ DT := (tri_geo d (by omega) hl).a_notMem

/-! ### Distances from a point -/

lemma cone_v : Data.InCone v₀ := by simp [Data.InCone, v₀]

lemma hv_left {δ : Tri m l} (hδ : δ ∈ DT) (g : Tri m l) :
    hw d hm hl v₀ (δ * g) = hw d hm hl v₀ g := by
  rw [hw_left, show rl d _ hl δ⁻¹ v₀ = v₀ from fix_v d _ hl (Subgroup.inv_mem _ hδ)]

lemma hv_one : hw d hm hl v₀ 1 = 1 := by simp [hw, v₀]
lemma hv_a : 1 < hw d hm hl v₀ a' := by
  have := hw_s d hm hl v₀ 1 a' ta2
  rw [one_mul, rl_a, inv_one, map_one] at this
  rw [this]
  have := d.n0
  simp [R, B, v₀, Data.na]; positivity
lemma hv_D {δ : Tri m l} (hδ : δ ∈ DT) : hw d hm hl v₀ δ = 1 := by
  have := hv_left d hm hl hδ 1; rwa [mul_one, hv_one] at this
lemma hv_tau : hw d hm hl v₀ τ = hw d hm hl v₀ a' := by
  have h := hw_SP d hm hl v₀ (tau_next 1)
  rw [one_mul, one_mul] at h
  rw [h, hv_left d hm hl bD]

include d hm hl in
/-- An edge from `x₀` to a point `xₙ`, `n ≥ 0`. -/
lemma adj_xx {δ : Tri m l} (hδ : δ ∈ DT) (n : ℕ) (h : SP (δ * a') (τ ^ n)) : δ = b' := by
  have h1 := hw_SP d hm hl v₀ h
  rw [hv_left d hm hl hδ] at h1
  have ha := hv_a d hm hl
  have hu := up d hm hl cone_v 0 (by rw [zero_add, pow_zero, pow_one, hv_one, hv_tau]; exact ha.le)
  rcases Nat.lt_trichotomy n 1 with hn | hn | hn
  · obtain rfl : n = 0 := by omega
    rw [pow_zero, hv_one] at h1; linarith
  · subst hn
    rw [pow_one] at h
    have h2 := h.trans (by simpa using tau_next (m := m) (l := l) 1)
    have h3 : a' * (δ⁻¹ * b') * a' ∈ DT := by
      unfold SP at h2
      rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left ta2, ← mul_assoc, mul_assoc a'] at h2
    exact (inv_mul_eq_one.1 (aD d hm hl (Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) bD) h3))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h2 := (hu (j + 1)).2.2.1 (by omega)
    rw [zero_add, pow_one, hv_tau, show 1 + (j + 1) = 1 + j + 1 by ring, ← h1] at h2
    exact absurd h2 (lt_irrefl _)

include d hm hl in
/-- An edge from `x₀` to a point `yₙ`, `n ≥ 0`. -/
lemma adj_xy {δ : Tri m l} (hδ : δ ∈ DT) (n : ℕ) (h : SP (δ * a') (τ ^ n * a')) : δ = 1 := by
  have h1 := hw_SP d hm hl v₀ h
  rw [hv_left d hm hl hδ] at h1
  have ha := hv_a d hm hl
  have hu := up d hm hl cone_v 0 (by rw [zero_add, pow_zero, pow_one, hv_one, hv_tau]; exact ha.le)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, one_mul] at h
    have h3 : a' * δ⁻¹ * a' ∈ DT := by
      unfold SP at h
      rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left ta2] at h
    exact inv_eq_one.1 (aD d hm hl (Subgroup.inv_mem _ hδ) h3)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h2 := (hu j).2.2.2
    rw [zero_add, pow_one, hv_tau, ← h1] at h2
    exact absurd h2 (lt_irrefl _)

include d hm hl in
/-- `(ac)ⁱ` in `D` only if `l ∣ i`. -/
lemma ac_ord' (i : ℕ) (h : (a' * c') ^ i ∈ DT) : l ∣ i := (tri_geo d (show 3 ≤ m by omega) hl).ac_ord i h

include d hm hl in
/-- No edge from `y₀` to `yₙ`. -/
lemma adj_yy {δ : Tri m l} (hδ : δ ∈ DT) (n : ℕ) (h : SP (a' * δ * a') (τ ^ n * a')) : False := by
  have G := tri_geo d (show 3 ≤ m by omega) hl
  have hcone := rl_cone d (show 3 ≤ m by omega) hl a'⁻¹ v₀ cone_v
  have e1 : ∀ g, hw d hm hl (rl d (by omega) hl a'⁻¹ v₀) g = hw d hm hl v₀ (a' * g) := fun g =>
    (hw_left d hm hl v₀ a' g).symm
  have ha := hv_a d hm hl
  rcases Nat.lt_trichotomy n 1 with hn | hn | hn
  · obtain rfl : n = 0 := by omega
    rw [pow_zero, one_mul, mul_assoc] at h
    have := h.left a'
    rw [← mul_assoc, ta2, one_mul] at this
    unfold SP at this
    have h2 := Subgroup.mul_mem _ hδ this
    rw [mul_one, mul_inv_rev, inv_eq_of_mul_eq_one_left ta2] at h2
    have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) h2
    rw [inv_mul_cancel_left] at h3
    have h4 := Subgroup.mul_mem _ h3 hδ
    rw [inv_mul_cancel_right] at h4
    exact a_nD d hm hl h4
  · subst hn
    have h1 : SP (b' * δ * a') (a' * c' * a') := by
      have := h.left (b' * a')
      have e2 : b' * a' * (a' * δ * a') = b' * δ * a' := by
        simp only [mul_assoc]; rw [← mul_assoc a' a', ta2, one_mul]
      have e3 : b' * a' * (τ ^ 1 * a') = a' * c' * a' := by
        rw [pow_one, tau]; simp only [mul_assoc]
        rw [← mul_assoc a' a', ta2, one_mul, ← mul_assoc b' b', tb2, one_mul]
      rwa [e2, e3] at this
    have hδ' := Subgroup.mul_mem _ (bD (m := m) (l := l)) hδ
    have haca : a' * c' * a' ∈ ET := Subgroup.mul_mem _ (Subgroup.mul_mem _ aE cE) aE
    have h2 := hw_SP d hm hl d.ξ h1
    have h3 := G.nearE (by omega) (e := 1) (Subgroup.one_mem _) hδ' (by
      rw [one_mul]; exact (h2.trans (G.hE _ haca)).le)
    have h5 : ∀ i, 0 < i → i < 4 → (a' * c') ^ i ∉ DT := fun i h0 h4 h6 => by
      have := Nat.le_of_dvd h0 (ac_ord' d hm hl i h6); omega
    rcases h3 with h3 | h3 <;> rw [h3] at h1 <;> unfold SP at h1
    · apply h5 1 (by omega) (by omega)
      rw [one_mul, inv_eq_of_mul_eq_one_left ta2, ← mul_assoc, ← mul_assoc, ta2, one_mul] at h1
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ cD h1) cD
      rwa [← mul_assoc, tc2, one_mul, ← pow_one (a' * c')] at this
    · apply h5 3 (by omega) (by omega)
      rw [mul_inv_rev, c_inv, inv_eq_of_mul_eq_one_left ta2] at h1
      have := Subgroup.mul_mem _ h1 cD
      simpa [pow_succ, mul_assoc] using this
  · have hτ : hw d hm hl v₀ (a' * τ) = hw d hm hl v₀ a' := by
      have : a' * τ = b' * a' * c' := by rw [tau]; simp only [← mul_assoc]; rw [ta2, one_mul]
      rw [this, hw_c, hv_left d hm hl bD]
    have h1 := up_y d hm hl hcone (by rw [e1, e1, ta2, hv_one, hτ]; exact ha.le)
    have h2 := (up d hm hl hcone 1 h1)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h3 := (h2 j).2.2.2
    rw [show 1 + 1 + j = 1 + j + 1 by ring] at h3
    have h4 := hw_SP d hm hl (rl d (by omega) hl a'⁻¹ v₀) h
    have h5 : hw d hm hl v₀ (a' * (a' * δ * a')) = hw d hm hl v₀ (a' * τ) := by
      rw [← mul_assoc, ← mul_assoc, ta2, one_mul, hv_left d hm hl hδ, hτ]
    rw [← h4, e1 (a' * δ * a'), h5, ← e1] at h3
    rw [pow_one] at h1
    exact absurd (h1.trans_lt h3) (lt_irrefl _)

local notation "ST" => Subgroup.closure {ta m l, tb m l}

include d hm hl in
/-- **Lemma 14 (ii).** An edge between two points of the loop lies in a triple of the loop. -/
theorem ring_tri {s s' δ : Tri m l} (hs : s = 1 ∨ s = a') (hs' : s' = 1 ∨ s' = a') (hδ : δ ∈ DT) (n : ℤ)
    (h : SP (s * δ * a') (τ ^ n * s')) : ∃ e : ℤ, (τ ^ e)⁻¹ * (s * δ) ∈ ST := by
  have aS : a' ∈ ST := Subgroup.subset_closure (by simp)
  have bS : b' ∈ ST := Subgroup.subset_closure (by simp)
  -- edges from `x₀`
  have key : ∀ (δ s' : Tri m l) (n : ℤ), δ ∈ DT → (s' = 1 ∨ s' = a') → SP (δ * a') (τ ^ n * s') →
      ∃ e : ℤ, (τ ^ e)⁻¹ * δ ∈ ST := by
    intro δ s' n hδ hs' h
    have hcδ := Subgroup.mul_mem _ (cD (m := m) (l := l)) hδ
    have e1 : (τ ^ (-1 : ℤ))⁻¹ = τ := by simp
    have ccδ : c' * (c' * δ) = δ := by rw [← mul_assoc, tc2, one_mul]
    rcases hs' with rfl | rfl
    · rw [mul_one] at h
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · rw [zpow_natCast] at h
        exact ⟨0, by rw [adj_xx d hm hl hδ k h]; simpa using bS⟩
      · have h1 := (h.left c').trans (c_x _)
        rw [neg_neg, zpow_natCast, ← mul_assoc] at h1
        have h2 := adj_xx d hm hl hcδ k h1
        refine ⟨-1, ?_⟩
        rw [e1, ← ccδ, h2, ← mul_assoc, tau_c]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ aS bS) aS) bS
    · by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [zpow_natCast] at h
        exact ⟨0, by rw [adj_xy d hm hl hδ k h]; simp⟩
      · have h1 := (h.left c').trans (c_y _)
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
        rw [hk, zpow_natCast, ← mul_assoc] at h1
        have h2 := adj_xy d hm hl hcδ k h1
        refine ⟨-1, ?_⟩
        rw [e1, ← ccδ, h2, mul_one, tau_c]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ aS bS) aS
  rcases hs with rfl | rfl
  · rw [one_mul] at h ⊢; exact key δ s' n hδ hs' h
  · rcases hs' with rfl | rfl
    · -- turn the edge round
      rw [mul_one] at h
      set δ₁ := (τ ^ n)⁻¹ * (a' * δ * a') with hδ₁
      have h1 : δ₁ ∈ DT := by
        have := h.symm; unfold SP at this; exact this
      obtain ⟨e, he⟩ := key δ₁ a' (-n) h1 (Or.inr rfl) (by
        have : δ₁ * a' = τ ^ (-n) * a' * δ := by
          rw [hδ₁, zpow_neg]; simp only [mul_assoc, ta2, mul_one]
        rw [this]; exact (SP.of_mul _ hδ).symm)
      refine ⟨n + e, ?_⟩
      have := Subgroup.mul_mem _ he aS
      rw [hδ₁] at this
      have e2 : (τ ^ e)⁻¹ * ((τ ^ n)⁻¹ * (a' * δ * a')) * a' = (τ ^ (n + e))⁻¹ * (a' * δ) := by
        rw [zpow_add, mul_inv_rev]; simp only [mul_assoc, ta2, mul_one]
      rwa [e2] at this
    · exfalso
      by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [zpow_natCast] at h
        exact adj_yy d hm hl hδ k h
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
        set δ₁ := (τ ^ n * a')⁻¹ * (a' * δ * a') with hδ₁
        have h1 : δ₁ ∈ DT := h.symm
        refine adj_yy d hm hl h1 k ?_
        have : a' * δ₁ * a' = τ ^ k * a' * δ := by
          rw [hδ₁, ← zpow_natCast, ← hk, zpow_neg, mul_inv_rev, inv_eq_of_mul_eq_one_left ta2]
          simp only [← mul_assoc, ta2, one_mul]; simp only [mul_assoc, ta2, mul_one]
        rw [this]; exact (SP.of_mul _ hδ).symm

/-! ### Faces: the cosets of `⟨a, c⟩` -/

/-- `cos (2πk/l) ≤ cos (2π/l)` for `0 < k < l`. -/
lemma re_ω_pow {k : ℕ} (hl : 4 ≤ l) (h0 : 0 < k) (hk : k < l) : (d.ω ^ k).re ≤ d.q ^ 2 - d.σ ^ 2 := by
  have hm0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h1 : d.ω ^ k = Complex.exp ((-(k * (2 * π / l)) : ℝ) * Complex.I) := by
    rw [← inv_inv d.ω, d.ω_inv hl, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : d.q ^ 2 - d.σ ^ 2 = cos (2 * π / l) := by
    rw [show 2 * π / l = 2 * (π / l) by ring, cos_two_mul, ← d.hq]; linear_combination -d.hqσ
  rw [h1, Complex.exp_ofReal_mul_I_re, h2, cos_neg]
  have hp := pi_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have hk2 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hk
  have e : (l : ℝ) * (2 * π / l) = 2 * π := by field_simp
  have hpos : 0 < 2 * π / l := by positivity
  by_cases h : k * (2 * π / l) ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi hpos.le h (by nlinarith)
  · rw [← cos_two_pi_sub]
    push Not at h
    refine cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith) ?_
    nlinarith

lemma ω_norm (k : ℕ) : (d.ω ^ k).re ^ 2 + (d.ω ^ k).im ^ 2 = 1 := by
  have h1 : Complex.normSq d.ω = 1 := by
    have := d.hqσ
    simp only [Data.ω, Complex.normSq_neg, map_pow, Complex.normSq_mk]
    rw [show d.σ * d.σ + d.q * d.q = 1 by linarith]; norm_num
  have h2 : Complex.normSq (d.ω ^ k) = 1 := by rw [map_pow, h1, one_pow]
  rw [Complex.normSq_apply] at h2; linarith

/-- The direction from `x₀` to another point of its face `⟨a, c⟩` lies between the two edges of the
face at `x₀`. -/
lemma sector (hm3 : 3 ≤ m) {y : Tri m l} (hy : y ∈ ET) (hyD : y ∉ DT) :
    0 < (rl d hm3 hl y v₀).2.1 ∧
      (d.x * (rl d hm3 hl y v₀).2.2) ^ 2 ≤ (d.q * (rl d hm3 hl y v₀).2.1) ^ 2 := by
  obtain ⟨k, hk, hyk⟩ := (mem_dih ta2 tc2 (by omega) tac).1 hy
  have e0 : rl d hm3 hl y v₀ = rl d hm3 hl ((a' * c') ^ k) v₀ := by
    rcases hyk with rfl | rfl
    · rfl
    · rw [map_mul, Module.End.mul_apply]
      rw [show rl d hm3 hl c' v₀ = v₀ from fix_v d hm3 hl cD]
  have h0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso; apply hyD
      rcases hyk with rfl | rfl
      · rw [pow_zero]; exact Subgroup.one_mem _
      · rw [pow_zero, one_mul]; exact cD
    · exact h
  rw [e0]
  set w := rl d hm3 hl ((a' * c') ^ k) v₀ with hw'
  obtain ⟨h1, h2⟩ := d.pac_pow k v₀
  have hwe : ((d.pa * Data.pc) ^ k) v₀ = w := by
    rw [hw', rl_apply, map_pow, map_mul, rho_a, rho_c]
  rw [hwe] at h1 h2
  have hP := re_ω_pow d hl h0 hk
  have hN := ω_norm d k
  set P := (d.ω ^ k).re
  set Q := (d.ω ^ k).im
  have hσ := d.σ0; have hn := d.n0; have hx := d.x0; have hq := d.q0
  have hqσ := d.hqσ; have hxn := d.hxn
  have g1 := congrArg Complex.re h2
  have g2 := congrArg Complex.im h2
  simp only [Data.U, v₀, Complex.mul_re, Complex.mul_im] at g1 g2
  simp only [B, v₀, Data.ξ] at h1
  have k2 : w.2.2 * d.σ = - (d.n₀ * Q) := by
    rw [g2]; field_simp; simp; ring
  have k1 : -w.1 * d.n₀ + w.2.1 * d.x = - (d.n₀ * P) := by
    field_simp at g1; simp at g1; linarith
  have k3 : w.2.1 * d.σ ^ 2 = d.x * d.n₀ * (1 - P) := by
    rw [← hxn]; linear_combination d.x * k1 - d.n₀ * h1
  have hP1 : 0 < 1 - P := by nlinarith [pow_pos hσ 2]
  constructor
  · have : 0 < w.2.1 * d.σ ^ 2 := by rw [k3]; positivity
    exact (pos_iff_pos_of_mul_pos this).2 (by positivity)
  · have h4 : (d.x * w.2.2) ^ 2 * d.σ ^ 4 ≤ (d.q * w.2.1) ^ 2 * d.σ ^ 4 := by
      have e1 : (d.x * w.2.2) ^ 2 * d.σ ^ 4 = (d.x * d.n₀) ^ 2 * (d.σ ^ 2 * Q ^ 2) := by
        rw [show (d.x * w.2.2) ^ 2 * d.σ ^ 4 = d.x ^ 2 * d.σ ^ 2 * (w.2.2 * d.σ) ^ 2 by ring, k2]; ring
      have e2 : (d.q * w.2.1) ^ 2 * d.σ ^ 4 = (d.x * d.n₀) ^ 2 * (d.q ^ 2 * (1 - P) ^ 2) := by
        rw [show (d.q * w.2.1) ^ 2 * d.σ ^ 4 = d.q ^ 2 * (w.2.1 * d.σ ^ 2) ^ 2 by ring, k3]; ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : d.q ^ 2 * (1 - P) ^ 2 - d.σ ^ 2 * Q ^ 2 = (1 - P) * (d.q ^ 2 - d.σ ^ 2 - P) := by
        rw [show Q ^ 2 = 1 - P ^ 2 by linarith]
        linear_combination (-(1 - P) * P) * hqσ
      nlinarith [mul_nonneg hP1.le (sub_nonneg.2 hP)]
    exact le_of_mul_le_mul_right h4 (by positivity)

/-- Two vectors in the sector do not differ by a rotation `ζⁱ`, `0 < i < m`. -/
lemma sector_rot (hm3 : 3 ≤ m) {z z' : ℂ} (h1 : 0 < z.re) (h2 : (d.x * z.im) ^ 2 ≤ (d.q * z.re) ^ 2)
    (h1' : 0 < z'.re) (h2' : (d.x * z'.im) ^ 2 ≤ (d.q * z'.re) ^ 2) {i : ℕ} (hi : i < m)
    (h : z' = d.ζ ^ i * z) : i = 0 := by
  by_contra h0
  have h3 := d.re_ζ_pow hm3 (Nat.pos_of_ne_zero h0) hi
  have hSC := d.hSC
  have hN : Complex.normSq (d.ζ ^ i) = 1 := by
    rw [map_pow, show Complex.normSq d.ζ = 1 by
      simp only [Data.ζ, Complex.normSq_mk]
      rw [show (d.C ^ 2 - d.S ^ 2) * (d.C ^ 2 - d.S ^ 2) + 2 * d.S * d.C * (2 * d.S * d.C) =
        (d.S ^ 2 + d.C ^ 2) ^ 2 by ring, hSC, one_pow], one_pow]
  rw [Complex.normSq_apply] at hN
  set P := (d.ζ ^ i).re
  set Q := (d.ζ ^ i).im
  have g1 : z'.re = P * z.re - Q * z.im := by rw [h, Complex.mul_re]
  have g2 : z'.im = P * z.im + Q * z.re := by rw [h, Complex.mul_im]
  set X := z.re; set Y := z.im; set X' := z'.re; set Y' := z'.im
  have hx := d.x0; have hq := d.q0; have hC := d.C0; have hS := d.S0; have hxS := d.hx
  have e1 : X' * X + Y' * Y = P * (X ^ 2 + Y ^ 2) := by rw [g1, g2]; ring
  have e2 : X' ^ 2 + Y' ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [g1, g2]; linear_combination (X ^ 2 + Y ^ 2) * hN
  set r := X ^ 2 + Y ^ 2 with hr
  have hr0 : 0 < r := by positivity
  -- `x² r ≤ (x² + q²) X²`
  have f1 : d.x ^ 2 * r ≤ (d.x ^ 2 + d.q ^ 2) * X ^ 2 := by rw [hr]; nlinarith
  have f2 : d.x ^ 2 * r ≤ (d.x ^ 2 + d.q ^ 2) * X' ^ 2 := by rw [← e2]; nlinarith
  have f3 : d.x ^ 2 * r ≤ (d.x ^ 2 + d.q ^ 2) * (X' * X) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (d.x ^ 2 * r) ^ 2 = (d.x ^ 2 * r) * (d.x ^ 2 * r) := by ring
      _ ≤ ((d.x ^ 2 + d.q ^ 2) * X ^ 2) * ((d.x ^ 2 + d.q ^ 2) * X' ^ 2) :=
        mul_le_mul f1 f2 (by positivity) (by positivity)
      _ = _ := by ring
  have f4 : -(d.q ^ 2 * r) ≤ (d.x ^ 2 + d.q ^ 2) * (Y' * Y) := by
    have t1 : (d.x ^ 2 + d.q ^ 2) * Y ^ 2 ≤ d.q ^ 2 * r := by nlinarith
    have t2 : (d.x ^ 2 + d.q ^ 2) * Y' ^ 2 ≤ d.q ^ 2 * r := by nlinarith
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).1
    calc ((d.x ^ 2 + d.q ^ 2) * (Y' * Y)) ^ 2 =
        ((d.x ^ 2 + d.q ^ 2) * Y ^ 2) * ((d.x ^ 2 + d.q ^ 2) * Y' ^ 2) := by ring
      _ ≤ (d.q ^ 2 * r) * (d.q ^ 2 * r) := mul_le_mul t1 t2 (by positivity) (by positivity)
      _ = _ := by ring
  have f5 : (d.x ^ 2 - d.q ^ 2) * r ≤ (d.x ^ 2 + d.q ^ 2) * (P * r) := by rw [← e1]; nlinarith
  have f6 : d.x ^ 2 - d.q ^ 2 ≤ (d.x ^ 2 + d.q ^ 2) * P := by
    refine le_of_mul_le_mul_right ?_ hr0; linarith
  have f7 : d.x ^ 2 - d.q ^ 2 ≤ (d.x ^ 2 + d.q ^ 2) * (d.C ^ 2 - d.S ^ 2) :=
    f6.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have f8 : (d.x * d.S) ^ 2 ≤ (d.q * d.C) ^ 2 := by nlinarith
  have := (abs_le_of_sq_le_sq' f8 (by positivity)).2
  linarith

include d hm hl in
/-- **Two faces at `x₀`** with another common point are equal. -/
lemma two_faces {δ x y : Tri m l} (hδ : δ ∈ DT) (hx : x ∈ ET) (hy : y ∈ ET) (hyD : y ∉ DT)
    (h : SP (δ * x) y) : δ = 1 ∨ δ = c' := by
  have hm3 : 3 ≤ m := by omega
  have G := tri_geo d hm3 hl
  have key : ∀ i < m, ∀ y ∈ ET, y ∉ DT → SP ((b' * c') ^ i * x) y → i = 0 := by
    intro i hi y hy hyD h
    have hxD : x ∉ DT := fun hx' => hyD (by
      have h1 : (b' * c') ^ i * x ∈ DT := Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ bD cD) i) hx'
      have := Subgroup.mul_mem _ h1 h
      rwa [mul_inv_cancel_left] at this)
    obtain ⟨s1, s2⟩ := sector d hl hm3 hx hxD
    obtain ⟨s3, s4⟩ := sector d hl hm3 hy hyD
    refine sector_rot d hm3 (z := Data.u (rl d hm3 hl x v₀)) (z' := Data.u (rl d hm3 hl y v₀)) s1 s2 s3 s4 hi ?_
    have h1 : rl d hm3 hl y v₀ = rl d hm3 hl ((b' * c') ^ i * x) v₀ := by
      conv_lhs => rw [show y = (b' * c') ^ i * x * (((b' * c') ^ i * x)⁻¹ * y) by group]
      rw [map_mul _ ((b' * c') ^ i * x), Module.End.mul_apply]
      congr 1; exact fix_v d hm3 hl h
    rw [h1, map_mul, Module.End.mul_apply]
    exact (rho_bc d hm3 hl i _).1
  obtain ⟨i, hi, rfl | rfl⟩ := (G.dih (by omega)).1 hδ
  · left; rw [key i hi y hy hyD h, pow_zero]
  · right
    have h1 : SP ((b' * c') ^ i * x) (c' * y) := by
      have := h.left c'
      rwa [mul_assoc c' _ x, ← mul_assoc c' c', tc2, one_mul] at this
    rw [key i hi (c' * y) (Subgroup.mul_mem _ cE hy) (fun h2 => hyD (by
      have := Subgroup.mul_mem _ (cD (m := m) (l := l)) h2
      rwa [← mul_assoc, tc2, one_mul] at this)) h1, pow_zero, mul_one]

section Faces
include d hm hl

lemma b_ne : b' ≠ 1 ∧ b' ≠ c' ∧ b' * c' ≠ 1 ∧ b' * c' ≠ c' ∧ b' * c' * b' ≠ 1 ∧ b' * c' * b' ≠ c' := by
  have G := tri_geo d (show 3 ≤ m by omega) hl
  have h : ∀ i, 0 < i → i < 5 → (b' * c') ^ i ≠ 1 := fun i h0 h5 h => by
    have := Nat.le_of_dvd h0 (G.bc_ord i h); omega
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  rw [pow_one] at h1
  have hb : b' ≠ 1 := fun e => h2 (by rw [e, one_mul, pow_two, tc2])
  refine ⟨hb, fun e => h1 (by rw [e, tc2]), h1, fun e => hb (by simpa using e), fun e => ?_, fun e => h2 ?_⟩
  · have : c' = 1 := by
      calc c' = b' * (b' * c' * b') * b' := by
            simp only [mul_assoc, tb2, mul_one]; rw [← mul_assoc, tb2, one_mul]
        _ = 1 := by rw [e, mul_one, tb2]
    exact G.bc_c 0 (by rw [this]; simp)
  · rw [pow_two, ← mul_assoc, e, tc2]

lemma DE {x : Tri m l} (hx : x ∈ ET) (hxD : x ∈ DT) : x = 1 ∨ x = c' := by
  obtain ⟨k, hk, h⟩ := (mem_dih ta2 tc2 (by omega) tac).1 hx
  have h1 : (a' * c') ^ k ∈ DT := by
    rcases h with rfl | rfl
    · exact hxD
    · have := Subgroup.mul_mem _ hxD cD
      rwa [mul_assoc, tc2, mul_one] at this
  have h2 := Nat.eq_zero_of_dvd_of_lt (ac_ord' d hm hl k h1) hk
  rw [h2, pow_zero, one_mul] at h
  exact h

lemma aca_nD : a' * c' * a' ∉ DT := fun h => by
  have := aD d hm hl cD h
  exact (tri_geo d (show 3 ≤ m by omega) hl).bc_c 0 (by rw [this]; simp)

lemma hx_E {e : Tri m l} (he : e ∈ ET) : hw d hm hl d.ξ e = hw d hm hl d.ξ 1 :=
  (tri_geo d (show 3 ≤ m by omega) hl).hE e he

/-- At a point of a face the neighbours that are not higher are on the face. -/
lemma face_near {e δ : Tri m l} (he : e ∈ ET) (hδ : δ ∈ DT)
    (h : hw d hm hl d.ξ (e * δ * a') ≤ hw d hm hl d.ξ 1) : δ = 1 ∨ δ = c' :=
  (tri_geo d (show 3 ≤ m by omega) hl).nearE (by omega) he hδ h

/-- the heights over the face `g₀⟨a, c⟩` -/
lemma face_ht (g₀ g : Tri m l) :
    hw d hm hl (rl d (by omega) hl g₀ d.ξ) g = hw d hm hl d.ξ (g₀⁻¹ * g) := by
  rw [hw_left, inv_inv]

lemma face_cone (g₀ : Tri m l) : Data.InCone (rl d (show 3 ≤ m by omega) hl g₀ d.ξ) :=
  rl_cone d _ hl g₀ _ d.cone_ξ

/-- Faces through `x₀`. -/
lemma face_x {δ x : Tri m l} (hδ : δ ∈ DT) (hx : x ∈ ET) (n : ℕ)
    (h : SP (δ * x) (τ ^ n) ∨ SP (δ * x) (τ ^ n * a')) :
    x = 1 ∨ x = c' ∨ δ ∈ ET ∨ b' * δ ∈ ET := by
  have cE' := cE (m := m) (l := l)
  have hδi := Subgroup.inv_mem _ hδ
  set w := rl d (show 3 ≤ m by omega) hl δ d.ξ with hw'
  have hW : ∀ g, hw d hm hl w g = hw d hm hl d.ξ (δ⁻¹ * g) := face_ht d hm hl δ
  have hc := face_cone d hm hl δ
  have h1 : hw d hm hl w 1 = hw d hm hl d.ξ 1 := by
    rw [hW, mul_one]; have := hw_D d hm hl d.ξ 1 hδi; rwa [one_mul] at this
  have hr : ∀ z, SP (δ * x) z → hw d hm hl w z = hw d hm hl d.ξ 1 := fun z hz => by
    rw [← hw_SP d hm hl w hz, hW, inv_mul_cancel_left, hx_E d hm hl hx]
  by_cases hle : hw d hm hl w τ ≤ hw d hm hl d.ξ 1
  · right; right; right
    have h2 := tau_next (m := m) (l := l) 1
    rw [one_mul, one_mul] at h2
    rw [hw_SP d hm hl w h2, hW, ← mul_assoc] at hle
    have h3 := face_near d hm hl (e := 1) (Subgroup.one_mem _) (Subgroup.mul_mem _ hδi bD)
      (by rwa [one_mul])
    have h4 : b' * δ = (δ⁻¹ * b')⁻¹ := by rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left tb2]
    rw [h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [inv_one]; exact Subgroup.one_mem _
    · exact Subgroup.inv_mem _ cE'
  · push Not at hle
    have hu := up d hm hl hc 0 (by rw [zero_add, pow_zero, pow_one, h1]; exact hle.le)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, one_mul] at h
      rcases h with h | h
      · have h2 : δ * x ∈ DT := by
          have := Subgroup.inv_mem _ h; rwa [mul_one, inv_inv] at this
        have h3 := Subgroup.mul_mem _ hδi h2
        rw [inv_mul_cancel_left] at h3
        rcases DE d hm hl hx h3 with h4 | h4
        exacts [Or.inl h4, Or.inr (Or.inl h4)]
      · right; right; left
        have h2 := hr _ h
        rw [hW] at h2
        have h3 := face_near d hm hl (e := 1) (Subgroup.one_mem _) hδi (by rw [one_mul]; exact h2.le)
        rw [← inv_inv δ]
        refine Subgroup.inv_mem _ ?_
        rcases h3 with h3 | h3 <;> rw [h3]
        exacts [Subgroup.one_mem _, cE']
    · exfalso
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hu := hu j
      rw [zero_add, pow_one] at hu
      rcases h with h | h
      · have := hr _ h; linarith [hu.2.1]
      · have := hr _ h; linarith [hu.2.2.2]

/-- Faces through `y₀` and `yₙ`. -/
lemma face_y {δ x : Tri m l} (hδ : δ ∈ DT) (hx : x ∈ ET) (n : ℕ) (hn : 0 < n)
    (h : SP (a' * δ * x) (τ ^ n * a')) : b' * δ ∈ ET := by
  have cE' := cE (m := m) (l := l)
  have hδi := Subgroup.inv_mem _ hδ
  have hai : (a')⁻¹ = a' := inv_eq_of_mul_eq_one_left ta2
  set w := rl d (show 3 ≤ m by omega) hl (a' * δ) d.ξ with hw'
  have hW : ∀ g, hw d hm hl w g = hw d hm hl d.ξ (δ⁻¹ * (a' * g)) := fun g => by
    rw [face_ht d hm hl, mul_inv_rev, hai, mul_assoc]
  have hc := face_cone d hm hl (a' * δ)
  have h1 : hw d hm hl w a' = hw d hm hl d.ξ 1 := by
    rw [hW, ta2, mul_one]; have := hw_D d hm hl d.ξ 1 hδi; rwa [one_mul] at this
  have hr : ∀ z, SP (a' * δ * x) z → hw d hm hl w z = hw d hm hl d.ξ 1 := fun z hz => by
    rw [← hw_SP d hm hl w hz, face_ht d hm hl, inv_mul_cancel_left, hx_E d hm hl hx]
  have h4 : b' * δ = (δ⁻¹ * b')⁻¹ := by rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left tb2]
  by_cases hle : hw d hm hl w τ ≤ hw d hm hl d.ξ 1
  · have h2 : δ⁻¹ * (a' * τ) = 1 * (δ⁻¹ * b') * a' * c' := by
      rw [tau]; simp only [← mul_assoc, one_mul]; rw [mul_assoc δ⁻¹, ta2, mul_one]
    rw [hW, h2, hw_c] at hle
    have h3 := face_near d hm hl (e := 1) (Subgroup.one_mem _) (Subgroup.mul_mem _ hδi bD) hle
    rw [h4]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [inv_one]; exact Subgroup.one_mem _
    · exact Subgroup.inv_mem _ cE'
  · push Not at hle
    have hy := up_y d hm hl hc (by rw [h1]; exact hle.le)
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    · exfalso
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn1
      have hu := (up d hm hl hc 1 hy j).2.2.2
      rw [show 1 + 1 + j = 1 + j + 1 by ring, hr _ h] at hu
      rw [pow_one] at hy
      linarith
    · obtain rfl : n = 1 := by omega
      have h5 : SP (b' * δ * x) (a' * c' * a') := by
        have := h.left (b' * a')
        have e2 : b' * a' * (a' * δ * x) = b' * δ * x := by
          simp only [mul_assoc]; rw [← mul_assoc a' a', ta2, one_mul]
        have e3 : b' * a' * (τ ^ 1 * a') = a' * c' * a' := by
          rw [pow_one, tau]; simp only [mul_assoc]
          rw [← mul_assoc a' a', ta2, one_mul, ← mul_assoc b' b', tb2, one_mul]
        rwa [e2, e3] at this
      have := two_faces d hm hl (Subgroup.mul_mem _ bD hδ) hx
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ aE cE) aE) (aca_nD d hm hl) h5
      rcases this with h3 | h3 <;> rw [h3]
      exacts [Subgroup.one_mem _, cE']

/-- **Lemma 14 (iii).** A face with two points of the loop is one of `τᵉ⟨a, c⟩`, `τᵉb⟨a, c⟩`. -/
theorem face_pair {s s' δ x : Tri m l} (hs : s = 1 ∨ s = a') (hs' : s' = 1 ∨ s' = a') (hδ : δ ∈ DT)
    (hx : x ∈ ET) (n : ℤ) (h : SP (s * δ * x) (τ ^ n * s')) :
    x = 1 ∨ x = c' ∨ ∃ e : ℤ, (τ ^ e)⁻¹ * (s * δ) ∈ ET ∨ (τ ^ e * b')⁻¹ * (s * δ) ∈ ET := by
  have hbi : (b')⁻¹ = b' := inv_eq_of_mul_eq_one_left tb2
  have aE' := aE (m := m) (l := l)
  have cE' := cE (m := m) (l := l)
  have hbτ : b' * τ = a' * b' * c' := by
    rw [tau, braid]; simp only [← mul_assoc]; rw [tb2, one_mul]
  have key : ∀ (δ x s' : Tri m l) (n : ℤ), δ ∈ DT → x ∈ ET → (s' = 1 ∨ s' = a') →
      SP (δ * x) (τ ^ n * s') →
      x = 1 ∨ x = c' ∨ ∃ e : ℤ, (τ ^ e)⁻¹ * δ ∈ ET ∨ (τ ^ e * b')⁻¹ * δ ∈ ET := by
    intro δ x s' n hδ hx hs' h
    have hcδ := Subgroup.mul_mem _ (cD (m := m) (l := l)) hδ
    have pos : ∀ k : ℕ, (SP (δ * x) (τ ^ k) ∨ SP (δ * x) (τ ^ k * a')) →
        x = 1 ∨ x = c' ∨ ∃ e : ℤ, (τ ^ e)⁻¹ * δ ∈ ET ∨ (τ ^ e * b')⁻¹ * δ ∈ ET := fun k hk => by
      rcases face_x d hm hl hδ hx k hk with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨0, Or.inl (by simpa using h)⟩)
      · exact Or.inr (Or.inr ⟨0, Or.inr (by rw [zpow_zero, one_mul, hbi]; exact h)⟩)
    have neg : ∀ k : ℕ, (SP (c' * δ * x) (τ ^ k) ∨ SP (c' * δ * x) (τ ^ k * a')) →
        x = 1 ∨ x = c' ∨ ∃ e : ℤ, (τ ^ e)⁻¹ * δ ∈ ET ∨ (τ ^ e * b')⁻¹ * δ ∈ ET := fun k hk => by
      rcases face_x d hm hl hcδ hx k hk with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨0, Or.inl ?_⟩)
        have := Subgroup.mul_mem _ cE' h
        rw [← mul_assoc, tc2, one_mul] at this
        simpa using this
      · refine Or.inr (Or.inr ⟨-1, Or.inr ?_⟩)
        have e1 : (τ ^ (-1 : ℤ) * b')⁻¹ * δ = a' * (b' * (c' * δ)) := by
          rw [mul_inv_rev, hbi, zpow_neg, inv_inv, zpow_one, hbτ]; simp only [mul_assoc]
        rw [e1]; exact Subgroup.mul_mem _ aE' h
    rcases hs' with rfl | rfl
    · rw [mul_one] at h
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · rw [zpow_natCast] at h; exact pos k (Or.inl h)
      · have h1 := (h.left c').trans (c_x _)
        rw [neg_neg, zpow_natCast, ← mul_assoc] at h1
        exact neg k (Or.inl h1)
    · by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [zpow_natCast] at h; exact pos k (Or.inr h)
      · have h1 := (h.left c').trans (c_y _)
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
        rw [hk, zpow_natCast, ← mul_assoc] at h1
        exact neg k (Or.inr h1)
  have hbδ : ∀ δ : Tri m l, b' * δ ∈ ET → (τ ^ (1 : ℤ))⁻¹ * (a' * δ) ∈ ET := fun δ h => by
    have e1 : (τ ^ (1 : ℤ))⁻¹ * (a' * δ) = c' * (a' * (b' * δ)) := by
      rw [zpow_one, tau_inv]; simp only [mul_assoc]; rw [← mul_assoc a' a', ta2, one_mul]
    rw [e1]; exact Subgroup.mul_mem _ cE' (Subgroup.mul_mem _ aE' h)
  rcases hs with rfl | rfl
  · rw [one_mul] at h ⊢; exact key δ x s' n hδ hx hs' h
  · have hxi := Subgroup.inv_mem _ hx
    rcases hs' with rfl | rfl
    · rw [mul_one] at h
      set δ₁ := (τ ^ n)⁻¹ * (a' * δ * x) with hδ₁
      have h1 : δ₁ ∈ DT := h.symm
      have h2 := key δ₁ x⁻¹ a' (-n) h1 hxi (Or.inr rfl) (by
        have : δ₁ * x⁻¹ = τ ^ (-n) * a' * δ := by
          rw [hδ₁, zpow_neg]; simp only [mul_assoc, mul_inv_cancel, mul_one]
        rw [this]; exact (SP.of_mul _ hδ).symm)
      rcases h2 with h2 | h2 | ⟨e, h2⟩
      · exact Or.inl (inv_eq_one.1 h2)
      · right; left; rw [← inv_inv x, h2, c_inv]
      · refine Or.inr (Or.inr ⟨n + e, h2.imp (fun h2 => ?_) (fun h2 => ?_)⟩)
        · have := Subgroup.mul_mem _ h2 hxi
          have e2 : (τ ^ e)⁻¹ * δ₁ * x⁻¹ = (τ ^ (n + e))⁻¹ * (a' * δ) := by
            rw [hδ₁, zpow_add]; group
          rwa [e2] at this
        · have := Subgroup.mul_mem _ h2 hxi
          have e2 : (τ ^ e * b')⁻¹ * δ₁ * x⁻¹ = (τ ^ (n + e) * b')⁻¹ * (a' * δ) := by
            rw [hδ₁, zpow_add]; group
          rwa [e2] at this
    · rcases lt_trichotomy n 0 with hn | hn | hn
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
        set δ₁ := (τ ^ n * a')⁻¹ * (a' * δ * x) with hδ₁
        have h1 : δ₁ ∈ DT := h.symm
        have e0 : a' * δ₁ = τ ^ k * (a' * δ * x) := by
          rw [hδ₁, ← zpow_natCast, ← hk, zpow_neg, mul_inv_rev, inv_eq_of_mul_eq_one_left ta2]
          simp only [← mul_assoc, ta2, one_mul]
        have h2 := face_y d hm hl h1 hxi k (by omega) (by
          rw [e0, show τ ^ k * (a' * δ * x) * x⁻¹ = τ ^ k * a' * δ by group]
          exact (SP.of_mul _ hδ).symm)
        have h3 := Subgroup.mul_mem _ (hbδ δ₁ h2) hxi
        refine Or.inr (Or.inr ⟨n + 1, Or.inl ?_⟩)
        have e2 : (τ ^ (1 : ℤ))⁻¹ * (a' * δ₁) * x⁻¹ = (τ ^ (n + 1))⁻¹ * (a' * δ) := by
          rw [e0, ← zpow_natCast, ← hk, zpow_add]; group
        rwa [e2] at h3
      · subst hn
        rw [zpow_zero, one_mul] at h
        have h1 : δ * x ∈ DT := by
          have := Subgroup.inv_mem _ h
          rwa [mul_inv_rev, inv_inv, mul_assoc a' δ, inv_mul_cancel_left] at this
        have h2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) h1
        rw [inv_mul_cancel_left] at h2
        rcases DE d hm hl hx h2 with h4 | h4
        exacts [Or.inl h4, Or.inr (Or.inl h4)]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
        rw [zpow_natCast] at h
        exact Or.inr (Or.inr ⟨1, Or.inl (hbδ δ (face_y d hm hl hδ hx k (by omega) h))⟩)

lemma SP_one {x : Tri m l} (hx : x ∈ ET) (h : SP x 1) : x = 1 ∨ x = c' := by
  refine DE d hm hl hx ?_
  have := Subgroup.inv_mem _ h; rwa [mul_one, inv_inv] at this
lemma SP_a {x : Tri m l} (hx : x ∈ ET) (h : SP x a') : x = a' ∨ x = a' * c' := by
  have h1 := DE d hm hl (x := a' * x) (Subgroup.mul_mem _ aE hx) (by
    have := Subgroup.inv_mem _ h
    rwa [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_left ta2] at this)
  have h2 : x = a' * (a' * x) := by rw [← mul_assoc, ta2, one_mul]
  rcases h1 with h1 | h1
  · left; rw [h2, h1, mul_one]
  · right; rw [h2, h1]

/-- The face `⟨a, c⟩` meets the loop only in `y₋₁, x₀, y₀`. -/
theorem face_zero {s' x : Tri m l} (hs' : s' = 1 ∨ s' = a') (hx : x ∈ ET) (n : ℤ)
    (h : SP x (τ ^ n * s')) :
    x = 1 ∨ x = c' ∨ x = a' ∨ x = a' * c' ∨ x = c' * a' ∨ x = c' * a' * c' := by
  obtain ⟨n1, n2, -, -, -, -⟩ := b_ne d hm hl
  have h1 : hw d hm hl d.ξ 1 < hw d hm hl d.ξ τ := by
    have h2 := tau_next (m := m) (l := l) 1
    rw [one_mul] at h2
    rw [hw_SP d hm hl _ h2]
    by_contra h3; push Not at h3
    rcases face_near d hm hl (e := 1) (Subgroup.one_mem _) bD h3 with h | h
    exacts [n1 h, n2 h]
  have hu := up d hm hl d.cone_ξ 0 (by rw [zero_add, pow_zero, pow_one]; exact h1.le)
  have pos : ∀ x ∈ ET, ∀ k : ℕ, (SP x (τ ^ k) → x = 1 ∨ x = c') ∧
      (SP x (τ ^ k * a') → x = a' ∨ x = a' * c') := by
    intro x hx k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, one_mul]; exact ⟨SP_one d hm hl hx, SP_a d hm hl hx⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hu := hu j
      rw [zero_add, pow_one] at hu
      constructor <;> intro h <;> exfalso <;> have h3 := hw_SP d hm hl d.ξ h <;>
        rw [hx_E d hm hl hx] at h3
      · linarith [hu.2.1]
      · linarith [hu.2.2.2]
  have cc : ∀ y : Tri m l, c' * (c' * y) = y := fun y => by rw [← mul_assoc, tc2, one_mul]
  rcases hs' with rfl | rfl
  · rw [mul_one] at h
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast] at h
      rcases (pos x hx k).1 h with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · have h1 := (h.left c').trans (c_x _)
      rw [neg_neg, zpow_natCast] at h1
      rcases (pos _ (Subgroup.mul_mem _ cE hx) k).1 h1 with h | h
      · right; left; rw [← cc x, h, mul_one]
      · left; rw [← cc x, h, tc2]
  · by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [zpow_natCast] at h
      rcases (pos x hx k).2 h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have h1 := (h.left c').trans (c_y _)
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
      rw [hk, zpow_natCast] at h1
      rcases (pos _ (Subgroup.mul_mem _ cE hx) k).2 h1 with h | h
      · right; right; right; right; left; rw [← cc x, h]
      · right; right; right; right; right; rw [← cc x, h, mul_assoc]

/-- The face `b⟨a, c⟩` meets the loop only in `x₀, x₁`. -/
theorem face_one {s' x : Tri m l} (hs' : s' = 1 ∨ s' = a') (hx : x ∈ ET) (n : ℤ)
    (h : SP (b' * x) (τ ^ n * s')) : x = 1 ∨ x = c' ∨ x = a' ∨ x = a' * c' := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := b_ne d hm hl
  have hbi : (b')⁻¹ = b' := inv_eq_of_mul_eq_one_left tb2
  have bb : ∀ y : Tri m l, b' * (b' * y) = y := fun y => by rw [← mul_assoc, tb2, one_mul]
  have aE' := aE (m := m) (l := l)
  have hbτ : b' * τ = a' * b' * c' := by
    rw [tau, braid]; simp only [← mul_assoc]; rw [tb2, one_mul]
  set w := rl d (show 3 ≤ m by omega) hl b' d.ξ with hw'
  have hW : ∀ g, hw d hm hl w g = hw d hm hl d.ξ (b' * g) := fun g => by
    rw [face_ht d hm hl, hbi]
  have hr : ∀ x ∈ ET, ∀ z, SP (b' * x) z → hw d hm hl w z = hw d hm hl d.ξ 1 := fun x hx z hz => by
    rw [← hw_SP d hm hl w hz, hW, bb, hx_E d hm hl hx]
  have t0 : SP τ (b' * a') := by have := tau_next (m := m) (l := l) 1; rwa [one_mul, one_mul] at this
  have ht : hw d hm hl w τ = hw d hm hl d.ξ 1 := hr a' aE' _ t0.symm
  have ht2 : hw d hm hl d.ξ 1 < hw d hm hl w (τ ^ 2) := by
    have e : SP (τ ^ 2) (τ * b' * a') := by rw [pow_two]; exact tau_next τ
    have e2 : b' * (τ * b' * a') = a' * (b' * c' * b') * a' := by
      rw [← mul_assoc, ← mul_assoc, hbτ]; simp only [mul_assoc]
    rw [hw_SP d hm hl w e, hW, e2]
    by_contra h3; push Not at h3
    rcases face_near d hm hl aE' (Subgroup.mul_mem _ (Subgroup.mul_mem _ bD cD) bD) h3 with h | h
    exacts [n5 h, n6 h]
  have hu := up d hm hl (face_cone d hm hl b') 1 (by rw [pow_one]; exact ht.le.trans ht2.le)
  have noy : ∀ x ∈ ET, ∀ k : ℕ, ¬ SP (b' * x) (τ ^ k * a') := by
    intro x hx k h
    have h3 := hr x hx _ h
    rcases Nat.lt_trichotomy k 1 with hk | hk | hk
    · obtain rfl : k = 0 := by omega
      rw [pow_zero, one_mul, hW] at h3
      rcases face_near d hm hl (e := 1) (Subgroup.one_mem _) bD (by rw [one_mul]; exact h3.le) with h | h
      exacts [n1 h, n2 h]
    · subst hk
      have e2 : b' * (τ ^ 1 * a') = a' * (b' * c') * a' := by
        rw [pow_one, ← mul_assoc, hbτ]; simp only [mul_assoc]
      rw [hW, e2] at h3
      rcases face_near d hm hl aE' (Subgroup.mul_mem _ bD cD) h3.le with h | h
      exacts [n3 h, n4 h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
      have := (hu j).2.2.2
      rw [show 1 + 1 + j = 1 + j + 1 by ring, h3] at this
      exact absurd (ht2.trans this) (lt_irrefl _)
  have nox : ∀ x ∈ ET, ∀ k : ℕ, 2 ≤ k → ¬ SP (b' * x) (τ ^ k) := by
    intro x hx k hk h
    have h3 := hr x hx _ h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have := (hu j).2.1
    rw [show 1 + 1 + j = 2 + j by ring, h3] at this
    exact absurd (ht2.trans_le this) (lt_irrefl _)
  -- the reflection `aba`
  have hA : ∀ n : ℤ, τ * c' * τ ^ n = τ ^ (1 - n) * c' := fun n => by
    rw [mul_assoc, c_zpow, ← mul_assoc, ← zpow_one_add]; rfl
  have hAx : τ * c' * (b' * x) = b' * (a' * x) := by
    rw [tau_c, braid]; simp only [mul_assoc]; rw [← mul_assoc b' b' x, tb2, one_mul]
  have hax := Subgroup.mul_mem _ aE' hx
  rcases hs' with rfl | rfl
  · rw [mul_one] at h
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [zpow_natCast] at h
      rcases Nat.lt_trichotomy k 1 with hk | hk | hk
      · obtain rfl : k = 0 := by omega
        have h1 : SP x 1 := by
          have := (h.trans (SP.of_mul _ (bD (m := m) (l := l)))).left b'
          rwa [bb, pow_zero, one_mul, tb2] at this
        rcases SP_one d hm hl hx h1 with h | h
        exacts [Or.inl h, Or.inr (Or.inl h)]
      · subst hk
        rw [pow_one] at h
        have h1 := (h.trans t0).left b'
        rw [bb, bb] at h1
        exact Or.inr (Or.inr (SP_a d hm hl hx h1))
      · exact absurd h (nox x hx k hk)
    · exfalso
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 1 - n by omega)
      have h1 := h.left (τ * c')
      rw [hAx, hA, hk, zpow_natCast] at h1
      exact nox _ hax k (by omega) (h1.trans (SP.of_mul _ cD).symm)
  · exfalso
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [zpow_natCast] at h
      exact noy x hx k h
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have h1 := h.left (τ * c')
      have e1 : τ * c' * (τ ^ n * a') = τ ^ k * a' * b' := by
        rw [← mul_assoc, hA, ← zpow_natCast, ← hk, sub_eq_neg_add, zpow_add_one, mul_assoc _ τ c', tau_c]
        simp only [mul_assoc, ta2, mul_one]
      rw [hAx, e1] at h1
      exact noy _ hax k (h1.trans (SP.of_mul _ bD).symm)

end Faces

end
end NoShort
