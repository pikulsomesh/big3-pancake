import DenseSharp.ExactSpec
import DenseSharp.ExactCode
import Dense.ExactSet

/-! **Few translates**: almost exact sets which are pairwise far apart number at most 3649. The
vectors `1_X - 1/3` have small energy for the collinearity form; their projections to the span of
the low energy vectors (at most 14 of them) form a spherical code with cosines at most `0.502`. -/

namespace DenseSharp

open Finset Matrix Dense

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ}

/-- the number of common lines, as a real number -/
noncomputable def cnR (pts : L → Finset P) (p q : P) : ℝ :=
  ∑ l, (if p ∈ pts l then 1 else 0) * (if q ∈ pts l then 1 else 0)

omit [DecidableEq L] in
lemma sum_cnR (x y : P → ℝ) :
    ∑ p, ∑ q, cnR pts p q * (x p * y q) = ∑ l, (∑ p ∈ pts l, x p) * ∑ p ∈ pts l, y p := by
  have h : ∀ (l : L) (f : P → ℝ), ∑ p ∈ pts l, f p = ∑ p, (if p ∈ pts l then 1 else 0) * f p := by
    intro l f; simp [ite_mul]
  simp only [h, sum_mul_sum]
  simp only [cnR, sum_mul]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

omit [DecidableEq L] in
lemma mat_cast (p q : P) :
    ((Lines.mat pts m p q : ℚ) : ℝ) = cnR pts p q - if p = q then (m : ℝ) else 0 := by
  simp only [Lines.mat, Lines.cn, cnR]; push_cast
  simp only [apply_ite ((↑) : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_natCast]

omit [DecidableEq L] in
lemma line_total (A : Lines pts m) (x : P → ℝ) :
    ∑ l, ∑ p ∈ pts l, x p = m * ∑ p, x p := by
  have h : ∀ l, ∑ p ∈ pts l, x p = ∑ p, if p ∈ pts l then x p else 0 := fun l => by
    rw [sum_ite_mem, univ_inter]
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, sum_const, A.deg p, nsmul_eq_mul]

section
variable (pts) (m)

/-- the collinearity form, with the constant part removed -/
noncomputable def Bm (s : ℝ) : Matrix P P ℝ := fun p q => cnR pts p q - s

end

omit [DecidableEq L] in
lemma Bm_form (s : ℝ) (x : P → ℝ) :
    x ⬝ᵥ (Bm pts s *ᵥ x) = ∑ l, (∑ p ∈ pts l, x p) ^ 2 - s * (∑ p, x p) ^ 2 := by
  have h := sum_cnR (pts := pts) x x
  simp only [← sq] at h
  rw [← h, sq, sum_mul_sum, mul_sum]
  simp only [dotProduct, mulVec, Bm, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

omit [DecidableEq L] in
lemma Bm_symm (s : ℝ) : (Bm pts s)ᵀ = Bm pts s := by
  ext p q; simp only [transpose_apply, Bm, cnR, mul_comm]

omit [DecidableEq L] in
lemma Bm_psd (A : Lines pts m) (hm : 0 < m) (hv : 0 < Fintype.card P) {s : ℝ}
    (hs : s * Fintype.card P ≤ 3 * m) (x : P → ℝ) :
    0 ≤ x ⬝ᵥ (Bm pts s *ᵥ x) := by
  rw [Bm_form]
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun _ : L => (1 : ℝ)) fun l => ∑ p ∈ pts l, x p
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, one_pow] at h1
  rw [line_total A] at h1
  have h2 : (3 * Fintype.card L : ℝ) = m * Fintype.card P := by exact_mod_cast A.count
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ l, (∑ p ∈ pts l, x p) ^ 2
  set t := ∑ p, x p
  have h3 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hv' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hv
  have h4 : (m : ℝ) * (3 * m * t ^ 2) ≤ m * (Fintype.card P * S) := by nlinarith
  have h5 := le_of_mul_le_mul_left h4 hm'
  have h6 : 0 ≤ (Fintype.card P : ℝ) * (S - s * t ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg t)]
  linarith [(mul_nonneg_iff_of_pos_left hv').1 h6]

omit [DecidableEq L] in
lemma Bm_frob (A : Lines pts m) (hv : 0 < Fintype.card P) :
    ∑ p, ∑ q, (Bm pts (2 * m / Fintype.card P) p q - if p = q then (m : ℝ) else 0) ^ 2 =
      2 * m * Fintype.card P - 4 * m ^ 2 := by
  have hv' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hv
  set v : ℝ := (Fintype.card P : ℝ)
  have e1 : ∀ p q, Bm pts (2 * m / v) p q - (if p = q then (m : ℝ) else 0) =
      ((Lines.mat pts m p q : ℚ) : ℝ) - 2 * m / v := fun p q => by
    rw [mat_cast, Bm]; ring
  have e2 : ∀ p q, (((Lines.mat pts m p q : ℚ) : ℝ) - 2 * m / v) ^ 2 =
      (1 - 4 * m / v) * ((Lines.mat pts m p q : ℚ) : ℝ) + (2 * m / v) ^ 2 := fun p q => by
    have := congrArg (fun z : ℚ => (z : ℝ)) (A.mat_sq p q)
    push_cast at this
    linear_combination this
  have e3 : ∑ p, ∑ q, ((Lines.mat pts m p q : ℚ) : ℝ) = 2 * m * v := by
    have := congrArg (fun z : ℚ => (z : ℝ)) A.sum_mat_one
    push_cast at this
    exact this
  simp only [e1, e2, sum_add_distrib, ← mul_sum, e3, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- the vector of a set -/
noncomputable def uvec (X : Finset P) (p : P) : ℝ := (if p ∈ X then 1 else 0) - 1 / 3

omit [Fintype L] [DecidableEq L] in
lemma uvec_dot (X Y : Finset P) :
    uvec X ⬝ᵥ uvec Y = (X ∩ Y).card - X.card / 3 - Y.card / 3 + Fintype.card P / 9 := by
  have h : ∀ p, uvec X p * uvec Y p = (if p ∈ X ∩ Y then 1 else 0) - (if p ∈ X then 1 else 0) / 3 -
      (if p ∈ Y then 1 else 0) / 3 + 1 / 9 := fun p => by
    simp only [uvec, mem_inter]; split_ifs <;> simp_all <;> norm_num
  simp only [dotProduct, h, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_boole, sum_const,
    card_univ, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

lemma uvec_energy (A : Lines pts m) (X : Finset P) {s : ℝ} (hs : 0 ≤ s) :
    uvec X ⬝ᵥ (Bm pts s *ᵥ uvec X) ≤ 4 * (bad pts X).card := by
  rw [Bm_form]
  have h1 : ∀ l, (∑ p ∈ pts l, uvec X p) ^ 2 ≤ if l ∈ bad pts X then 4 else 0 := fun l => by
    have e : ∑ p ∈ pts l, uvec X p = ((pts l).filter fun p => p ∈ X).card - 1 := by
      simp only [uvec, sum_sub_distrib, sum_boole, sum_const, A.three, nsmul_eq_mul]; norm_num
    rw [e]
    have h2 : (((pts l).filter fun p => p ∈ X).card : ℝ) ≤ 3 := by
      exact_mod_cast (card_filter_le _ _).trans (A.three l).le
    have h3 : (0 : ℝ) ≤ ((pts l).filter fun p => p ∈ X).card := by positivity
    by_cases hl : l ∈ bad pts X
    · rw [ite_eq_left hl]; nlinarith
    · rw [ite_eq_right hl]
      rw [Lines.mem_bad, not_not] at hl
      rw [hl]; norm_num
  have h2 := sum_le_sum fun l (_ : l ∈ univ) => h1 l
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h2
  have h3 : (univ.filter fun l => l ∈ bad pts X) = bad pts X := by ext; simp
  rw [h3] at h2
  nlinarith [mul_nonneg hs (sq_nonneg (∑ p, uvec X p))]

/-- padding a vector with zeros -/
def pad {r : ℕ} (x : Fin r → ℝ) (e : Fin 14) : ℝ := if h : (e : ℕ) < r then x ⟨e, h⟩ else 0

lemma pad_dot {r : ℕ} (hr : r ≤ 14) (x y : Fin r → ℝ) :
    gdot (pad x) (pad y) = ∑ a, x a * y a := by
  unfold gdot
  rw [← sum_subset (subset_univ (univ.map (Fin.castLEEmb hr))), sum_map]
  · refine sum_congr rfl fun a _ => ?_
    simp [pad, Fin.castLEEmb]
  · intro e _ he
    have : ¬ (e : ℕ) < r := fun h => he (mem_map.2 ⟨⟨e, h⟩, mem_univ _, by ext; simp⟩)
    simp [pad, this]

lemma dot_two_le (a b : P → ℝ) : 2 * |a ⬝ᵥ b| ≤ a ⬝ᵥ a + b ⬝ᵥ b := by
  have h1 : 0 ≤ (a - b) ⬝ᵥ (a - b) := sum_nonneg fun p _ => mul_self_nonneg _
  have h2 : 0 ≤ (a + b) ⬝ᵥ (a + b) := sum_nonneg fun p _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm b a] at h1 h2
  rcases abs_cases (a ⬝ᵥ b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

lemma proj_dot {r : ℕ} {w : Fin r → P → ℝ} (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0)
    (x y : P → ℝ) :
    ∑ a, (x ⬝ᵥ w a) * (y ⬝ᵥ w a) = x ⬝ᵥ y - (x - sproj w x) ⬝ᵥ (y - sproj w y) := by
  have h1 : sproj w x ⬝ᵥ y = ∑ a, (x ⬝ᵥ w a) * (y ⬝ᵥ w a) := by
    rw [sproj_dot]; simp only [dotProduct_comm (w _) y]
  have h2 : sproj w y ⬝ᵥ (x - sproj w x) = 0 := by
    simp only [sproj_dot, perp hw, mul_zero, sum_const_zero]
  have h3 : x ⬝ᵥ y = sproj w x ⬝ᵥ y + (x - sproj w x) ⬝ᵥ y := by
    rw [← add_dotProduct, add_sub_cancel]
  have h4 : (x - sproj w x) ⬝ᵥ y =
      (x - sproj w x) ⬝ᵥ sproj w y + (x - sproj w x) ⬝ᵥ (y - sproj w y) := by
    rw [← dotProduct_add, add_sub_cancel]
  rw [dotProduct_comm (x - sproj w x) (sproj w y), h2] at h4
  linarith

/-- **Few translates.** -/
theorem few_sharp (A : Lines pts m) (T : Finset (Finset P)) {n : ℕ} (hm : 0 < m)
    (hn : 10000 * n ≤ 30001 * m) (hv0 : 5998 * m ≤ 1000 * Fintype.card P)
    (hv : 10000 * Fintype.card P ≤ 90003 * m) (hc : ∀ X ∈ T, X.card = n)
    (hb : ∀ X ∈ T, 50000 * (bad pts X).card ≤ m * m)
    (hf : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → (500000 - 61) * m ≤ 500000 * (X \ Y).card) :
    T.card ≤ 3649 := by
  have hvpos : 0 < Fintype.card P := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hvpos
  have hvR : (10000 : ℝ) * Fintype.card P ≤ 90003 * m := by exact_mod_cast hv
  have hv0R : (5998 : ℝ) * m ≤ 1000 * Fintype.card P := by exact_mod_cast hv0
  have hnR : (10000 : ℝ) * n ≤ 30001 * m := by exact_mod_cast hn
  set v : ℝ := (Fintype.card P : ℝ)
  have hsv : 2 * m / v * v ≤ 3 * m := by rw [div_mul_cancel₀ _ hv'.ne']; linarith
  obtain ⟨r, hr, w, hw, hcut⟩ := spectral_cut (Bm_symm (pts := pts) (2 * m / v))
    (Bm_psd A hm hvpos hsv) (θ := m / 30) (l := m) (F := 2 * m * v - 4 * m ^ 2) (by linarith)
    (le_of_eq (Bm_frob A hvpos))
  have hr14 : r ≤ 14 := by
    by_contra h
    have h15 : (15 : ℝ) ≤ r := by exact_mod_cast (not_le.1 h)
    nlinarith [mul_le_mul_of_nonneg_right h15 (sq_nonneg ((m : ℝ) - m / 30))]
  -- the energies and the inner products
  set e : Finset P → P → ℝ := fun X => uvec X - sproj w (uvec X)
  set y : Finset P → Fin r → ℝ := fun X a => uvec X ⬝ᵥ w a
  set K : ℝ := n / 3 + v / 9
  have hE : ∀ X ∈ T, e X ⬝ᵥ e X ≤ 3 * m / 1250 := fun X hX => by
    have h1 := (hcut (uvec X)).trans (uvec_energy A X (by positivity))
    have h2 : (50000 : ℝ) * (bad pts X).card ≤ m * m := by exact_mod_cast hb X hX
    have h3 : (m : ℝ) / 30 * (e X ⬝ᵥ e X) ≤ m / 30 * (3 * m / 1250) := by
      simp only [e]; linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hE0 : ∀ X, 0 ≤ e X ⬝ᵥ e X := fun X => sum_nonneg fun p _ => mul_self_nonneg _
  have hyy : ∀ X Y, ∑ a, y X a * y Y a = uvec X ⬝ᵥ uvec Y - e X ⬝ᵥ e Y := fun X Y =>
    proj_dot hw _ _
  have hself : ∀ X ∈ T, uvec X ⬝ᵥ uvec X = K := fun X hX => by
    rw [uvec_dot, inter_self, hc X hX]; simp only [K, v]; ring
  have hfar : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → uvec X ⬝ᵥ uvec Y ≤ K - 499939 * m / 500000 := by
    intro X hX Y hY hXY
    have h1 : (499939 * m : ℝ) ≤ 500000 * (X \ Y).card := by exact_mod_cast hf X hX Y hY hXY
    have h2 : ((X \ Y).card + (X ∩ Y).card : ℝ) = n := by
      rw [← hc X hX]; exact_mod_cast card_sdiff_add_card_inter X Y
    rw [uvec_dot, hc X hX, hc Y hY]; simp only [K, v]; linarith
  -- the code
  set ρ : Finset P → ℝ := fun X => √(∑ a, y X a * y X a)
  have hK : K - 3 * m / 1250 > 0 := by simp only [K]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hρ : ∀ X ∈ T, K - 3 * m / 1250 ≤ ρ X ^ 2 ∧ 0 < ρ X := fun X hX => by
    have h1 : K - 3 * m / 1250 ≤ ∑ a, y X a * y X a := by
      rw [hyy, hself X hX]; linarith [hE X hX]
    rw [Real.sq_sqrt (by linarith)]
    exact ⟨h1, Real.sqrt_pos.2 (by linarith)⟩
  set X : Fin T.card → Finset P := fun k => (T.equivFin.symm k).1
  have hXT : ∀ k, X k ∈ T := fun k => (T.equivFin.symm k).2
  have hXinj : ∀ k k', k ≠ k' → X k ≠ X k' := fun k k' h h' =>
    h (T.equivFin.symm.injective (Subtype.ext h'))
  set z : Fin T.card → Fin 14 → ℝ := fun k => pad fun a => y (X k) a / ρ (X k)
  have hz : ∀ k k', gdot (z k) (z k') = (∑ a, y (X k) a * y (X k') a) / (ρ (X k) * ρ (X k')) :=
    fun k k' => by
      simp only [z]
      rw [pad_dot hr14, sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [div_mul_div_comm]
  refine code_bound T.card z (fun k => ?_) (fun k k' hkk => ?_)
  · rw [hz]
    obtain ⟨-, h2⟩ := hρ _ (hXT k)
    have h3 : ρ (X k) * ρ (X k) = ∑ a, y (X k) a * y (X k) a :=
      Real.mul_self_sqrt (sum_nonneg fun a _ => mul_self_nonneg _)
    rw [← h3, div_self (by positivity)]
  · rw [hz]
    obtain ⟨h1, h2⟩ := hρ _ (hXT k)
    obtain ⟨h3, h4⟩ := hρ _ (hXT k')
    have h5 : K - 3 * m / 1250 ≤ ρ (X k) * ρ (X k') := by
      nlinarith [mul_le_mul h1 h3 hK.le (sq_nonneg (ρ (X k)))]
    have h6 : ∑ a, y (X k) a * y (X k') a ≤ 251 / 500 * (K - 3 * m / 1250) := by
      rw [hyy, ]
      have h7 := hfar _ (hXT k) _ (hXT k') (hXinj k k' hkk)
      have h8 := dot_two_le (e (X k)) (e (X k'))
      have h9 := hE _ (hXT k)
      have h10 := hE _ (hXT k')
      have h11 := neg_abs_le (e (X k) ⬝ᵥ e (X k'))
      simp only [K] at h7 ⊢
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end DenseSharp
