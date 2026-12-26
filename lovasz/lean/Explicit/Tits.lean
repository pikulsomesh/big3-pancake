import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The geometric representation of a Coxeter group with finite orders, and Tits's lemma: `g` maps
the root of `s` to a nonnegative vector when `gs` is longer than `g`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Tits

open CoxeterSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : CoxeterMatrix ι}

/-- Gram matrix of the roots -/
noncomputable def gr (M : CoxeterMatrix ι) (i j : ι) : ℝ := -Real.cos (Real.pi / M i j)

/-- the bilinear form -/
noncomputable def B (M : CoxeterMatrix ι) (v w : ι → ℝ) : ℝ := ∑ i, ∑ j, v i * w j * gr M i j

/-- the root of `i` -/
def e (i : ι) : ι → ℝ := Pi.single i 1

lemma gr_symm (i j : ι) : gr M i j = gr M j i := by unfold gr; rw [M.symmetric]
lemma gr_self (i : ι) : gr M i i = 1 := by simp [gr, M.diagonal]

lemma B_symm (v w : ι → ℝ) : B M v w = B M w v := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gr_symm]; ring

lemma B_add (v v' w : ι → ℝ) : B M (v + v') w = B M v w + B M v' w := by
  simp only [B, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma B_smul (r : ℝ) (v w : ι → ℝ) : B M (r • v) w = r * B M v w := by
  simp only [B, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma B_add' (v w w' : ι → ℝ) : B M v (w + w') = B M v w + B M v w' := by
  rw [B_symm, B_add, B_symm w, B_symm w']
lemma B_smul' (r : ℝ) (v w : ι → ℝ) : B M v (r • w) = r * B M v w := by
  rw [B_symm, B_smul, B_symm w]
lemma B_sub (v v' w : ι → ℝ) : B M (v - v') w = B M v w - B M v' w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v', B_add, B_smul]; ring
lemma B_sub' (v w w' : ι → ℝ) : B M v (w - w') = B M v w - B M v w' := by
  rw [B_symm, B_sub, B_symm w, B_symm w']

lemma B_e (v : ι → ℝ) (j : ι) : B M v (e j) = ∑ i, v i * gr M i j := by
  unfold B e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_apply]

lemma B_ee (i j : ι) : B M (e i) (e j) = gr M i j := by
  rw [B_e, Finset.sum_eq_single i] <;> simp +contextual [e, Pi.single_apply]

lemma B_eq (v w : ι → ℝ) : B M v w = ∑ j, w j * B M v (e j) := by
  rw [show ∑ j, w j * B M v (e j) = ∑ j, w j * ∑ i, v i * gr M i j by simp only [B_e]]
  simp only [B, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- the reflection in the root of `i` -/
noncomputable def σ (M : CoxeterMatrix ι) (i : ι) : Module.End ℝ (ι → ℝ) where
  toFun v := v - (2 * B M v (e i)) • e i
  map_add' v w := by rw [B_add]; module
  map_smul' r v := by rw [B_smul, RingHom.id_apply]; module

lemma σ_apply (i : ι) (v : ι → ℝ) : σ M i v = v - (2 * B M v (e i)) • e i := rfl

lemma σ_σ (i : ι) (v : ι → ℝ) : σ M i (σ M i v) = v := by
  simp only [σ_apply, B_sub, B_smul, B_ee, gr_self]; module

lemma B_σ (i : ι) (v w : ι → ℝ) : B M (σ M i v) (σ M i w) = B M v w := by
  simp only [σ_apply, B_sub, B_smul, B_ee, gr_self, B_sub', B_smul', B_symm (e i) w]; ring

/-- `sin(kθ)/sin θ` for `θ = π/m` -/
noncomputable def U (m : ℕ) (k : ℕ) : ℝ := Real.sin (k * (Real.pi / m)) / Real.sin (Real.pi / m)

lemma U_zero (m : ℕ) : U m 0 = 0 := by simp [U]

lemma sin_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

lemma U_one {m : ℕ} (hm : 2 ≤ m) : U m 1 = 1 := by simp [U, (sin_pos hm).ne']

lemma U_succ (m k : ℕ) : U m (k + 2) = 2 * Real.cos (Real.pi / m) * U m (k + 1) - U m k := by
  unfold U
  rw [← mul_div_assoc (2 * _), ← sub_div]
  congr 1
  push_cast
  rw [show ((k : ℝ) + 2) * (Real.pi / m) = (k + 1) * (Real.pi / m) + Real.pi / m by ring,
    show (k : ℝ) * (Real.pi / m) = (k + 1) * (Real.pi / m) - Real.pi / m by ring,
    Real.sin_add, Real.sin_sub]
  ring

lemma U_nonneg {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m) : 0 ≤ U m k := by
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) (sin_pos hm).le
  have h : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h' : (k : ℝ) ≤ m := by exact_mod_cast hk
  rw [← mul_div_assoc, div_le_iff₀ h]; nlinarith [Real.pi_pos]

lemma U_2m {m : ℕ} (hm : 2 ≤ m) : U m (2 * m) = 0 ∧ U m (2 * m + 1) = 1 := by
  have h : (m : ℝ) ≠ 0 := by positivity
  constructor
  · unfold U
    rw [show ((2 * m : ℕ) : ℝ) * (Real.pi / m) = 2 * Real.pi by push_cast; field_simp]; simp
  · unfold U
    rw [show ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / m) = Real.pi / m + 2 * Real.pi by
      push_cast; field_simp; ring, Real.sin_add_two_pi, div_self (sin_pos hm).ne']

lemma σ_other (i j : ι) : σ M i (e j) = e j + (2 * Real.cos (Real.pi / M i j)) • e i := by
  rw [σ_apply, B_ee, gr_symm, gr]; module
lemma σ_self (i : ι) : σ M i (e i) = - e i := by
  rw [σ_apply, B_ee, gr_self]; module

lemma pow_root {i j : ι} (hM : 2 ≤ M i j) (k : ℕ) :
    ((σ M i * σ M j) ^ k) (e i) = U (M i j) (2 * k + 1) • e i + U (M i j) (2 * k) • e j := by
  induction k with
  | zero => simp [U_one hM, U_zero]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, map_smul, Module.End.mul_apply,
      Module.End.mul_apply, σ_other j i, σ_self j, map_add, map_smul, map_neg, σ_self i, σ_other i j,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, U_succ _ (2 * k + 1),
      show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring, U_succ _ (2 * k),
      M.symmetric j i]
    module

lemma rel {i j : ι} (hM : 2 ≤ M i j) : (σ M i * σ M j) ^ M i j = 1 := by
  obtain ⟨h0, h1⟩ := U_2m hM
  have hi : ((σ M i * σ M j) ^ M i j) (e i) = e i := by rw [pow_root hM, h0, h1]; module
  have hj : ((σ M i * σ M j) ^ M i j) (e j) = e j := by
    have h := pow_root (M := M) (i := j) (j := i) (by rwa [M.symmetric]) (M i j)
    rw [M.symmetric j i, h0, h1, one_smul, zero_smul, add_zero] at h
    have hinv : (σ M i * σ M j) ^ M i j * (σ M j * σ M i) ^ M i j = 1 := by
      rw [← (show Commute (σ M i * σ M j) (σ M j * σ M i) from ?_).mul_pow]
      · convert one_pow _
        refine LinearMap.ext fun v => ?_
        simp [Module.End.mul_apply, σ_σ]
      · refine LinearMap.ext fun v => ?_
        simp [Module.End.mul_apply, σ_σ]
    have := congrArg (fun f => f (e j)) hinv
    simpa [Module.End.mul_apply, h] using this
  refine LinearMap.ext fun v => ?_
  have hc : 0 < 1 - Real.cos (Real.pi / M i j) ^ 2 := by
    have := sin_pos hM
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / M i j)]
  set c := Real.cos (Real.pi / M i j) with hcdef
  set x := B M v (e i)
  set y := B M v (e j)
  set u := v - ((x + c * y) / (1 - c ^ 2)) • e i - ((y + c * x) / (1 - c ^ 2)) • e j with hu
  have e1 : B M (e i) (e j) = -c := by rw [B_ee, gr]
  have e2 : B M (e j) (e i) = -c := by rw [B_symm, e1]
  have ui : B M u (e i) = 0 := by
    rw [hu, B_sub, B_sub, B_smul, B_smul, e2, B_ee, gr_self]
    change x - _ - _ = 0
    field_simp; ring
  have uj : B M u (e j) = 0 := by
    rw [hu, B_sub, B_sub, B_smul, B_smul, e1, B_ee, gr_self]
    change y - _ - _ = 0
    field_simp; ring
  have hfix : ∀ k, ((σ M i * σ M j) ^ k) u = u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, σ_apply j, uj]
      simp [σ_apply, ui]
  have hv : v = u + ((x + c * y) / (1 - c ^ 2)) • e i + ((y + c * x) / (1 - c ^ 2)) • e j := by
    rw [hu]; module
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, hi, hj, hfix, ← hv]; rfl

/-- all orders are finite -/
class Fin' (M : CoxeterMatrix ι) : Prop where
  two : ∀ i j, i ≠ j → 2 ≤ M i j

variable [F : Fin' M]

lemma liftable : M.IsLiftable (σ M) := fun i j => by
  by_cases h : i = j
  · subst h
    refine LinearMap.ext fun v => ?_
    rw [M.diagonal, pow_one, Module.End.mul_apply, σ_σ]; rfl
  · exact rel (F.two i j h)

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

/-- the representation -/
noncomputable def ρ : W →* Module.End ℝ (ι → ℝ) := cs.lift ⟨σ M, liftable⟩

lemma ρ_simple (i : ι) : ρ cs (cs.simple i) = σ M i := cs.lift_apply_simple _ i

lemma ρ_mul (g h : W) (v : ι → ℝ) : ρ cs (g * h) v = ρ cs g (ρ cs h v) := by
  rw [map_mul]; rfl
lemma ρ_one (v : ι → ℝ) : ρ cs 1 v = v := by rw [map_one]; rfl

lemma B_ρ (g : W) (v w : ι → ℝ) : B M (ρ cs g v) (ρ cs g w) = B M v w := by
  induction g using cs.simple_induction_left generalizing v w with
  | one => simp [ρ_one]
  | mul_simple_left g i ih => rw [ρ_mul, ρ_mul, ρ_simple, B_σ, ih]

lemma B_ρ_left (g : W) (v w : ι → ℝ) : B M (ρ cs g v) w = B M v (ρ cs g⁻¹ w) := by
  rw [← B_ρ cs g v, ← ρ_mul, mul_inv_cancel, ρ_one]

lemma alt_root {s t : ι} (hM : 2 ≤ M s t) (k : ℕ) :
    ρ cs (cs.wordProd (alternatingWord s t k)) (e s) =
      if Even k then U (M s t) (k + 1) • e s + U (M s t) k • e t
      else U (M s t) k • e s + U (M s t) (k + 1) • e t := by
  induction k with
  | zero => simp [alternatingWord, U_one hM, U_zero, ρ_one]
  | succ k ih =>
    rw [alternatingWord_succ', cs.wordProd_cons, ρ_mul, ih]
    by_cases h : Even k
    · rw [if_pos h, if_pos h, if_neg (by grind), ρ_simple, map_add, map_smul, map_smul,
        σ_self, σ_other, U_succ, M.symmetric t s]
      module
    · rw [if_neg h, if_neg h, if_pos (by grind), ρ_simple, map_add, map_smul, map_smul,
        σ_self, σ_other, U_succ]
      module

/-- **Tits's lemma.** -/
theorem pos_of_ascent (g : W) (s : ι) (h : cs.length g < cs.length (g * cs.simple s)) :
    0 ≤ ρ cs g (e s) := by
  induction hn : cs.length g using Nat.strong_induction_on generalizing g s with
  | _ n ih =>
  subst hn
  by_cases h1 : g = 1
  · subst h1
    rw [ρ_one]; intro i; by_cases hi : i = s <;> simp [e, Pi.single_apply, hi]
  obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one h1
  have hts : s ≠ t := by
    rintro rfl; exact absurd ht (by unfold CoxeterSystem.IsRightDescent; omega)
  have hM := F.two s t hts
  -- the longest alternating word at the end of `g`
  let Q : ℕ → Prop := fun k => ∃ g', g = g' * cs.wordProd (alternatingWord s t k) ∧
    cs.length g = cs.length g' + k
  have hQ1 : Q 1 := ⟨g * cs.simple t, by simp [alternatingWord], (cs.isRightDescent_iff.1 ht).symm⟩
  have hbd : ∀ k, Q k → k ≤ cs.length g := fun k ⟨g', _, h⟩ => by omega
  classical
  set k := Nat.findGreatest Q (cs.length g) with hk
  have hk1 : 1 ≤ k := Nat.le_findGreatest (hbd 1 hQ1) hQ1
  have hQk : Q k := Nat.findGreatest_spec (hbd 1 hQ1) hQ1
  obtain ⟨g', hg, hl⟩ := hQk
  have hnot : ¬ Q (k + 1) := fun h => by
    have := Nat.le_findGreatest (hbd _ h) h
    omega
  have hlen : ∀ j, cs.length (cs.wordProd (alternatingWord s t j)) ≤ j := fun j =>
    (cs.length_wordProd_le _).trans (by simp)
  clear_value k
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- neither `s` nor `t` is a descent of `g'`
  have hasc : ∀ x, x = s ∨ x = t → cs.length g' < cs.length (g' * cs.simple x) := by
    -- the first letter of the word
    have h1 : cs.length g' < cs.length (g' * cs.simple (if Even k' then t else s)) := by
      have e1 : g = g' * cs.simple (if Even k' then t else s) *
          cs.wordProd (alternatingWord s t k') := by
        rw [hg, alternatingWord_succ', cs.wordProd_cons, mul_assoc]
      have := cs.length_mul_le (g' * cs.simple (if Even k' then t else s))
        (cs.wordProd (alternatingWord s t k'))
      rw [← e1] at this
      have := hlen k'
      omega
    have h2 : cs.length g' < cs.length (g' * cs.simple (if Even (k' + 1) then t else s)) := by
      by_contra hcon
      have hd : cs.IsRightDescent g' (if Even (k' + 1) then t else s) := by
        have := cs.length_mul_simple_ne g' (if Even (k' + 1) then t else s)
        unfold CoxeterSystem.IsRightDescent; omega
      refine hnot ⟨g' * cs.simple (if Even (k' + 1) then t else s), ?_, ?_⟩
      · rw [alternatingWord_succ' s t (k' + 1), cs.wordProd_cons, hg]
        simp [mul_assoc]
      · have := cs.isRightDescent_iff.1 hd
        omega
    rintro x (rfl | rfl)
    · by_cases hp : Even k'
      · rwa [if_neg (by grind)] at h2
      · rwa [if_neg hp] at h1
    · by_cases hp : Even k'
      · rwa [if_pos hp] at h1
      · rwa [if_pos (by grind)] at h2
  have ps := ih _ (by omega) g' s (hasc s (Or.inl rfl)) rfl
  have pt := ih _ (by omega) g' t (hasc t (Or.inr rfl)) rfl
  -- the word is not too long
  have hkm : k' + 1 + 1 ≤ M s t := by
    by_contra hcon
    have hnr := cs.not_isReduced_alternatingWord t s (m := k' + 1 + 1)
      (by rw [M.symmetric]; omega) (by rw [M.symmetric]; omega)
    have hle := cs.length_wordProd_le (alternatingWord t s (k' + 1 + 1))
    rw [length_alternatingWord] at hle
    unfold CoxeterSystem.IsReduced at hnr
    rw [length_alternatingWord] at hnr
    have h3 : g * cs.simple s = g' * cs.wordProd (alternatingWord t s (k' + 1 + 1)) := by
      rw [alternatingWord_succ t s (k' + 1), cs.wordProd_concat, hg, mul_assoc]
    have := cs.length_mul_le g' (cs.wordProd (alternatingWord t s (k' + 1 + 1)))
    rw [← h3] at this
    omega
  rw [hg, ρ_mul, alt_root cs hM]
  have u1 := U_nonneg hM (show k' + 1 ≤ M s t by omega)
  have u2 := U_nonneg hM hkm
  split_ifs
  · rw [map_add, map_smul, map_smul]; exact add_nonneg (smul_nonneg u2 ps) (smul_nonneg u1 pt)
  · rw [map_add, map_smul, map_smul]; exact add_nonneg (smul_nonneg u1 ps) (smul_nonneg u2 pt)

lemma neg_of_descent (g : W) (s : ι) (h : cs.length (g * cs.simple s) < cs.length g) :
    ρ cs g (e s) ≤ 0 := by
  have := pos_of_ascent cs (g * cs.simple s) s (by simpa using h)
  rw [ρ_mul, ρ_simple, σ_self, map_neg] at this
  exact neg_nonneg.1 this

/-- The representation is faithful. -/
theorem faithful {g : W} (h : ∀ i, ρ cs g (e i) = e i) : g = 1 := by
  by_contra h1
  obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one h1
  have := neg_of_descent cs g t ht
  rw [h] at this
  have := this t
  simp [e] at this
  linarith

/-- vectors of the closed chamber -/
def Ch (M : CoxeterMatrix ι) (v : ι → ℝ) : Prop := ∀ i, B M v (e i) ≤ 0

lemma B_nonpos {v w : ι → ℝ} (hv : Ch M v) (hw : 0 ≤ w) : B M v w ≤ 0 := by
  rw [B_eq]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hv j)

lemma step {v : ι → ℝ} (hv : Ch M v) {g : W} {s : ι}
    (h : cs.length g < cs.length (cs.simple s * g)) : B M (ρ cs g v) (e s) ≤ 0 := by
  rw [B_ρ_left]
  refine B_nonpos hv (pos_of_ascent cs _ _ ?_)
  rw [cs.length_inv, ← cs.length_inv (g⁻¹ * _)]
  simpa using h

/-- Induction along shortest words, from the left. -/
lemma left_induction {P : W → Prop} (h1 : P 1)
    (hs : ∀ g s, cs.length g < cs.length (cs.simple s * g) → P g → P (cs.simple s * g)) (g : W) :
    P g := by
  induction hn : cs.length g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  subst hn
  by_cases hg : g = 1
  · rwa [hg]
  obtain ⟨s, h⟩ := cs.exists_leftDescent_of_ne_one hg
  have := hs (cs.simple s * g) s (by simpa [CoxeterSystem.IsLeftDescent] using h) (ih _ h _ rfl)
  simpa using this

/-- A group element moves a chamber vector up. -/
theorem up {v : ι → ℝ} (hv : Ch M v) (g : W) : v ≤ ρ cs g v := by
  induction g using left_induction cs with
  | h1 => rw [ρ_one]
  | hs g s h ih =>
    rw [ρ_mul, ρ_simple, σ_apply]
    have := step cs hv h
    refine ih.trans fun i => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have he : 0 ≤ e s i := by by_cases hi : i = s <;> simp [e, Pi.single_apply, hi]
    nlinarith

theorem B_up {v w : ι → ℝ} (hv : Ch M v) (hw : Ch M w) (g : W) :
    B M w (ρ cs g v) ≤ B M w v := by
  have := B_nonpos hw (sub_nonneg.2 (up cs hv g))
  rw [B_sub'] at this; linarith

end Tits
