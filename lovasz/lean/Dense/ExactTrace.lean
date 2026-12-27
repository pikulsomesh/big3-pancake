import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Systems of triples, and the trace inequality for the collinearity matrix. -/

namespace Dense

open Finset

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]

/-- Lines with 3 points, two points on at most one line, `m` lines at each point. -/
structure Lines (pts : L → Finset P) (m : ℕ) : Prop where
  three : ∀ l, (pts l).card = 3
  two : ∀ {p q l l'}, p ≠ q → p ∈ pts l → q ∈ pts l → p ∈ pts l' → q ∈ pts l' → l = l'
  deg : ∀ p, (univ.filter fun l => p ∈ pts l).card = m

namespace Lines
variable {pts : L → Finset P} {m : ℕ} (A : Lines pts m)

/-- number of common lines -/
noncomputable def cn (pts : L → Finset P) (p q : P) : ℚ :=
  ∑ l, (if p ∈ pts l then 1 else 0) * (if q ∈ pts l then 1 else 0)

/-- the collinearity matrix -/
noncomputable def mat (pts : L → Finset P) (m : ℕ) (p q : P) : ℚ :=
  cn pts p q - if p = q then (m : ℚ) else 0

/-- quadratic forms in `cn` -/
lemma sum_cn (u w : P → ℚ) :
    ∑ p, ∑ q, cn pts p q * (u p * w q) = ∑ l, (∑ p ∈ pts l, u p) * ∑ p ∈ pts l, w p := by
  have h : ∀ (l : L) (f : P → ℚ), ∑ p ∈ pts l, f p = ∑ p, (if p ∈ pts l then 1 else 0) * f p := by
    intro l f; simp [ite_mul]
  simp only [h, sum_mul_sum]
  simp only [cn, sum_mul]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

lemma sum_mat (u w : P → ℚ) :
    ∑ p, ∑ q, mat pts m p q * (u p * w q) =
      ∑ l, (∑ p ∈ pts l, u p) * (∑ p ∈ pts l, w p) - m * ∑ p, u p * w p := by
  rw [← sum_cn, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [mat, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

include A

lemma count : 3 * Fintype.card L = m * Fintype.card P := by
  have h : ∑ p : P, (univ.filter fun l => p ∈ pts l).card = ∑ l : L, (pts l).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by simp
  simp only [A.deg, A.three, sum_const, card_univ, smul_eq_mul] at h
  linarith

omit [Fintype P] in
lemma cn_self (p : P) : cn pts p p = m := by
  rw [cn, ← A.deg p, card_filter]; push_cast
  exact sum_congr rfl fun l _ => by split_ifs <;> simp

lemma mat_sq (p q : P) : mat pts m p q ^ 2 = mat pts m p q := by
  unfold mat
  by_cases h : p = q
  · subst h; rw [A.cn_self]; simp
  simp only [h, ite_false, sub_zero]
  by_cases h0 : ∃ l, p ∈ pts l ∧ q ∈ pts l
  · obtain ⟨l, h1, h2⟩ := h0
    have : cn pts p q = 1 := by
      unfold cn
      rw [sum_eq_single l (fun l' _ hl => ?_) (by simp)]
      · simp [h1, h2]
      · by_cases h3 : p ∈ pts l'
        · have h4 : q ∉ pts l' := fun h4 => hl (A.two h h3 h4 h1 h2)
          simp [h4]
        · simp [h3]
    rw [this]; norm_num
  · push Not at h0
    have : cn pts p q = 0 := by
      unfold cn
      refine sum_eq_zero fun l _ => ?_
      by_cases h3 : p ∈ pts l
      · simp [h0 l h3]
      · simp [h3]
    rw [this]; norm_num

lemma sum_mat_one : ∑ p, ∑ q, mat pts m p q = 2 * m * Fintype.card P := by
  have h := sum_mat (pts := pts) (m := m) (fun _ => 1) (fun _ => 1)
  simp only [mul_one, sum_const, A.three, card_univ, nsmul_eq_mul] at h
  have h1 : (3 * Fintype.card L : ℚ) = m * Fintype.card P := by exact_mod_cast A.count
  rw [h]; push_cast; linarith

/-- **The trace inequality.** For functions `w k` with sum zero and weights `c k`. -/
theorem trace {ι : Type*} [Fintype ι] (w : ι → P → ℚ) (c : ι → ℚ) (h0 : ∀ k, ∑ p, w k p = 0)
    (hP : 0 < Fintype.card P) :
    0 ≤ 2 * m * Fintype.card P - 4 * m ^ 2 +
      2 * ∑ k, c k * (∑ l, (∑ p ∈ pts l, w k p) ^ 2 - m * ∑ p, w k p ^ 2) +
      ∑ k, ∑ j, c k * c j * (∑ p, w k p * w j p) ^ 2 := by
  set v : ℚ := (Fintype.card P : ℚ) with hv
  have hv0 : 0 < v := by rw [hv]; exact_mod_cast hP
  set s : ℚ := 2 * m / v
  set B : P → P → ℚ := fun p q => ∑ k, c k * (w k p * w k q)
  have e1 : ∑ p, ∑ q, B p q = 0 := by
    simp only [B]
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← mul_zero (c k), ← zero_mul (∑ p, w k p), ← h0 k, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
  have e2 : ∑ p, ∑ q, mat pts m p q * B p q =
      ∑ k, c k * (∑ l, (∑ p ∈ pts l, w k p) ^ 2 - m * ∑ p, w k p ^ 2) := by
    simp only [B, mul_sum]
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have := sum_mat (pts := pts) (m := m) (w k) (w k)
    simp only [← pow_two] at this
    rw [← mul_sum, ← this, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have e3 : ∑ p, ∑ q, B p q ^ 2 = ∑ k, ∑ j, c k * c j * (∑ p, w k p * w j p) ^ 2 := by
    have : ∀ k j, c k * c j * (∑ p, w k p * w j p) ^ 2 =
        ∑ p, ∑ q, (c k * (w k p * w k q)) * (c j * (w j p * w j q)) := fun k j => by
      rw [pow_two, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [sum_congr rfl fun k _ => sum_congr rfl fun j _ => this k j]
    simp only [B, pow_two, sum_mul_sum]
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  have e4 : ∑ p, ∑ q, (mat pts m p q - s + B p q) ^ 2 =
      ∑ p, ∑ q, mat pts m p q + s ^ 2 * v ^ 2 + ∑ p, ∑ q, B p q ^ 2 -
        2 * s * ∑ p, ∑ q, mat pts m p q + 2 * ∑ p, ∑ q, mat pts m p q * B p q -
        2 * s * ∑ p, ∑ q, B p q := by
    have : ∀ p q, (mat pts m p q - s + B p q) ^ 2 = mat pts m p q + s ^ 2 + B p q ^ 2 -
        2 * s * mat pts m p q + 2 * (mat pts m p q * B p q) - 2 * s * B p q := fun p q => by
      linear_combination A.mat_sq p q
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    rw [← hv]; ring
  have h := sum_nonneg fun p (_ : p ∈ univ) =>
    sum_nonneg fun q (_ : q ∈ univ) => sq_nonneg (mat pts m p q - s + B p q)
  rw [e4, e1, e2, e3, A.sum_mat_one, ← hv] at h
  have h5 : s * v = 2 * m := div_mul_cancel₀ _ hv0.ne'
  have h6 : s ^ 2 * v ^ 2 = 4 * m ^ 2 := by rw [← mul_pow, h5]; ring
  have h7 : 2 * s * (2 * m * v) = 8 * m ^ 2 := by
    rw [show 2 * s * (2 * m * v) = 4 * m * (s * v) by ring, h5]; ring
  linarith

end Lines
end Dense
