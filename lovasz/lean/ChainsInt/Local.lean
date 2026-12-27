import DenseSharp.ExactFew
import ChainsInt.Eigen

/-! One step of local correction. For a function `u` on the points let `y` be its sums on the lines and
`g p = m u(p) - ∑ y(l)`, the sum over the lines at `p`. If a group is transitive on the lines, then the sum
of `g` on every line is at most `√6 |y|`: the matrix `m - Nᵀ N` has square trace `2 m v`. -/

namespace ChainsInt

open Finset Matrix Dense DenseSharp

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ}

section
variable (pts)

/-- the sums on the lines -/
def ls (u : P → ℝ) (l : L) : ℝ := ∑ p ∈ pts l, u p

/-- the corrected function, times `m` -/
noncomputable def corr (m : ℕ) (u : P → ℝ) (p : P) : ℝ :=
  m * u p - ∑ l ∈ univ.filter (fun l => p ∈ pts l), ls pts u l

/-- the matrix of common lines -/
noncomputable def cm : Matrix P P ℝ := fun p q => cnR pts p q

end

omit [Fintype P] [DecidableEq L] in
lemma cm_symm : (cm pts)ᵀ = cm pts := by
  ext p q; simp only [transpose_apply, cm, cnR, mul_comm]

omit [DecidableEq L] in
lemma cm_form (x y : P → ℝ) : x ⬝ᵥ (cm pts *ᵥ y) = ∑ l, ls pts x l * ls pts y l := by
  unfold ls
  rw [← sum_cnR (pts := pts) x y]
  simp only [dotProduct, mulVec, cm, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

omit [DecidableEq L] in
lemma cm_apply (u : P → ℝ) (p : P) :
    (cm pts *ᵥ u) p = ∑ l ∈ univ.filter (fun l => p ∈ pts l), ls pts u l := by
  have h := cm_form (pts := pts) (Pi.single p 1) u
  rw [single_dotProduct, one_mul] at h
  rw [h, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  have : ls pts (Pi.single p (1 : ℝ)) l = if p ∈ pts l then 1 else 0 := by
    simp only [ls, Pi.single_apply]; rw [sum_ite_eq']
  rw [this]; split_ifs <;> simp

omit [Fintype L] [DecidableEq L] in
lemma ls_ind (u : P → ℝ) (l : L) : ls pts u l = (fun p => if p ∈ pts l then (1 : ℝ) else 0) ⬝ᵥ u := by
  simp only [ls, dotProduct, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]

/-- There is a line on which the sum of every corrected function is small. -/
lemma one_line [Nonempty L] (A : Lines pts m) :
    ∃ l₀, ∀ u : P → ℝ, (ls pts (corr pts m u) l₀) ^ 2 ≤ 6 * ∑ l, (ls pts u l) ^ 2 := by
  obtain ⟨r, w, μ, h1, hA, hP⟩ := eigen (cm_symm (pts := pts))
  have hcu : ∀ u i, w i ⬝ᵥ (cm pts *ᵥ u) = μ i * (w i ⬝ᵥ u) := fun u i => by
    rw [symmB cm_symm, hA, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hμ : ∀ i, ∑ l, (ls pts (w i) l) ^ 2 = μ i := fun i => by
    have := cm_form (pts := pts) (w i) (w i)
    rw [hcu, h1, mul_one] at this
    rw [this]; exact sum_congr rfl fun l _ => sq _
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hμ i ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∀ i l, μ i = 0 → ls pts (w i) l = 0 := fun i l h => by
    have := (sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (ls pts (w i) l)).1 ((hμ i).trans h) l
      (mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  -- the trace
  have htr : ∑ i, (m - μ i) ^ 2 = 2 * m * Fintype.card P := by
    set ρ : P → P → ℝ := fun p q => ((Lines.mat pts m p q : ℚ) : ℝ)
    have hrow : ∀ i p, ρ p ⬝ᵥ w i = (μ i - m) * w i p := fun i p => by
      have h2 := congrFun (hA i) p
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [sub_mul, ← h2]
      simp only [dotProduct, ρ, mat_cast, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq,
        mem_univ, ite_true, mulVec, cm]
    have h2 : ∀ i, (m - μ i) ^ 2 = ∑ p, (w i ⬝ᵥ ρ p) * (w i ⬝ᵥ ρ p) := fun i => by
      have : ∀ p, (w i ⬝ᵥ ρ p) * (w i ⬝ᵥ ρ p) = (m - μ i) ^ 2 * (w i p * w i p) := fun p => by
        rw [dotProduct_comm, hrow]; ring
      simp only [this, ← mul_sum]
      have h3 := h1 i
      rw [dotProduct] at h3
      rw [h3, mul_one]
    simp only [h2]
    rw [sum_comm]
    rw [sum_congr rfl fun p _ => (hP (ρ p) (ρ p)).symm]
    simp only [dotProduct]
    have h3 : ∀ p q, ρ p q * ρ p q = ρ p q := fun p q => by
      have := congrArg (fun z : ℚ => (z : ℝ)) (A.mat_sq p q)
      push_cast at this
      rw [← sq]; exact this
    simp only [h3]
    have := congrArg (fun z : ℚ => (z : ℝ)) A.sum_mat_one
    push_cast at this
    exact this
  set κ : L → ℝ := fun l => ∑ i, (m - μ i) ^ 2 * (ls pts (w i) l) ^ 2 / μ i
  have hκ : ∑ l, κ l ≤ ∑ _l : L, (6 : ℝ) := by
    have h2 : ∑ l, κ l ≤ ∑ i, (m - μ i) ^ 2 := by
      simp only [κ]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_div, ← mul_sum, hμ, mul_div_assoc]
      exact mul_le_of_le_one_right (sq_nonneg _) (div_self_le_one _)
    have h3 : (3 * Fintype.card L : ℝ) = m * Fintype.card P := by exact_mod_cast A.count
    rw [sum_const, card_univ, nsmul_eq_mul]
    rw [htr] at h2
    linarith
  obtain ⟨l₀, -, hl⟩ := exists_le_of_sum_le univ_nonempty hκ
  refine ⟨l₀, fun u => ?_⟩
  have e1 : ls pts (corr pts m u) l₀ = ∑ i, (m - μ i) * (w i ⬝ᵥ u) * ls pts (w i) l₀ := by
    rw [ls_ind, hP]
    refine sum_congr rfl fun i _ => ?_
    have : corr pts m u = (m : ℝ) • u - cm pts *ᵥ u := by
      ext p; rw [corr, Pi.sub_apply, cm_apply]; rfl
    rw [this, dotProduct_sub, hcu, dotProduct_smul, smul_eq_mul, dotProduct_comm (w i), ← ls_ind]
    ring
  have e2 : ∑ l, (ls pts u l) ^ 2 = ∑ i, μ i * (w i ⬝ᵥ u) ^ 2 := by
    have := cm_form (pts := pts) u u
    simp only [← sq] at this
    rw [← this, hP]
    exact sum_congr rfl fun i _ => by rw [hcu]; ring
  have e3 := sum_mul_sq_le_sq_mul_sq univ (fun i => √(μ i) * (w i ⬝ᵥ u))
    fun i => (m - μ i) * ls pts (w i) l₀ / √(μ i)
  have e4 : ∑ i, √(μ i) * (w i ⬝ᵥ u) * ((m - μ i) * ls pts (w i) l₀ / √(μ i)) =
      ls pts (corr pts m u) l₀ := by
    rw [e1]
    refine sum_congr rfl fun i _ => ?_
    rcases (hμ0 i).eq_or_lt with h | h
    · rw [hz i l₀ h.symm]; simp
    · have := Real.sqrt_pos.2 h
      field_simp
  have e5 : ∑ i, (√(μ i) * (w i ⬝ᵥ u)) ^ 2 = ∑ l, (ls pts u l) ^ 2 := by
    rw [e2]; exact sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hμ0 i)]
  have e6 : ∑ i, ((m - μ i) * ls pts (w i) l₀ / √(μ i)) ^ 2 = κ l₀ :=
    sum_congr rfl fun i _ => by rw [div_pow, mul_pow, Real.sq_sqrt (hμ0 i)]
  rw [e4, e5, e6] at e3
  have h0 : 0 ≤ ∑ l, (ls pts u l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-! ### The group -/

variable {G : Type*} [Group G] [MulAction G P] [MulAction G L]
  (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
include hG

omit [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] in
lemma pts_smul (g : G) (l : L) : pts (g • l) = (pts l).map (MulAction.toPerm g).toEmbedding := by
  classical
  ext p
  rw [mem_map_equiv, ← hG g⁻¹, inv_smul_smul]; rfl

omit [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] in
/-- sums over a moved line -/
lemma sum_smul_line {M : Type*} [AddCommMonoid M] (g : G) (l : L) (f : P → M) :
    ∑ p ∈ pts (g • l), f p = ∑ p ∈ pts l, f (g • p) := by
  rw [pts_smul hG, sum_map]; rfl

/-- **Every line**: the sum of the corrected function is small on every line. -/
theorem corr_line [MulAction.IsPretransitive G L] (A : Lines pts m) (u : P → ℝ) (l : L) :
    (ls pts (corr pts m u) l) ^ 2 ≤ 6 * ∑ l, (ls pts u l) ^ 2 := by
  have : Nonempty L := ⟨l⟩
  obtain ⟨l₀, h⟩ := one_line A
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G l₀ l
  have h1 := h fun p => u (g • p)
  have h2 : ∀ l, ls pts (fun p => u (g • p)) l = ls pts u (g • l) := fun l =>
    (sum_smul_line hG g l u).symm
  have h3 : ∑ l, (ls pts (fun p => u (g • p)) l) ^ 2 = ∑ l, (ls pts u l) ^ 2 := by
    simp only [h2]
    exact Equiv.sum_comp (MulAction.toPerm g) fun l => (ls pts u l) ^ 2
  have h4 : ∀ p, corr pts m (fun p => u (g • p)) p = corr pts m u (g • p) := fun p => by
    simp only [corr, h2]
    congr 1
    refine sum_equiv (MulAction.toPerm g) (fun l => ?_) fun l _ => rfl
    simp only [mem_filter, mem_univ, true_and, MulAction.toPerm_apply, hG]
  rw [h3] at h1
  rw [ls, sum_smul_line hG]
  simpa only [ls, h4] using h1

omit hG in
omit [DecidableEq L] in
/-- The correction is small in the mean. -/
lemma corr_sum (A : Lines pts m) (u : P → ℝ) :
    ∑ p, (corr pts m u p - m * u p) ^ 2 ≤ 3 * m * ∑ l, (ls pts u l) ^ 2 := by
  have h1 : ∀ p, (corr pts m u p - m * u p) ^ 2 ≤
      m * ∑ l, if p ∈ pts l then (ls pts u l) ^ 2 else 0 := fun p => by
    have := sum_mul_sq_le_sq_mul_sq (univ.filter fun l => p ∈ pts l) (fun _ => (1 : ℝ)) (ls pts u)
    simp only [one_mul, one_pow, sum_const, A.deg, nsmul_eq_mul, mul_one] at this
    rw [← sum_filter]
    simpa only [corr, sub_sub_cancel_left, neg_sq] using this
  refine (sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm, mul_assoc, mul_left_comm (3 : ℝ), mul_sum (a := (3 : ℝ))]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, A.three, nsmul_eq_mul]
  norm_num

end ChainsInt
