import Explicit.Tits

/-! The group `Δ = ⟨a, b, c | a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1⟩`, `l ≥ 4`, `m ≥ 5`: heights of
the points `gD`, `D = ⟨b, c⟩`, and how neighbouring points are placed around a point. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Tiling

open Tits

/-- The Coxeter matrix with `|ab| = 3`, `|bc| = m`, `|ac| = l` (`a, b, c` are `0, 1, 2`). -/
def triM (l m : ℕ) (hl : 4 ≤ l) (hm : 5 ≤ m) : CoxeterMatrix (Fin 3) where
  M := !![1, 3, l; 3, 1, m; l, m, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp; try omega)

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}

instance : Fin' (triM l m hl hm) := ⟨fun i j h => by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp [triM]; try omega)⟩

/-- cosines -/
noncomputable def lam (l : ℕ) : ℝ := Real.cos (Real.pi / l)
noncomputable def gam (m : ℕ) : ℝ := Real.cos (Real.pi / m)

lemma cos_mono {k n : ℕ} (hk : 0 < k) (h : k ≤ n) : Real.cos (Real.pi / k) ≤ Real.cos (Real.pi / n) := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast h
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_
    (div_le_div_of_nonneg_left Real.pi_pos.le h1 h2)
  rw [div_le_iff₀ h1]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

lemma cos_lt {n : ℕ} (h : 2 ≤ n) : Real.cos (Real.pi / n) < 1 := by
  have h1 := Tits.sin_pos h
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / n), Real.cos_le_one (Real.pi / n)]

lemma lam_ge (hl : 4 ≤ l) : 7 / 10 ≤ lam l ∧ 1 ≤ 2 * lam l ^ 2 := by
  have h := cos_mono (by norm_num) hl
  have h4 : Real.cos (Real.pi / (4 : ℕ)) = √2 / 2 := by exact_mod_cast Real.cos_pi_div_four
  rw [h4] at h
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg _
  have h5 : 7 / 10 ≤ √2 / 2 := by nlinarith
  exact ⟨h5.trans h, by unfold lam; nlinarith⟩

lemma gam_ge (hm : 5 ≤ m) : 4 / 5 ≤ gam m := by
  have h := cos_mono (by norm_num) hm
  have h4 : Real.cos (Real.pi / (5 : ℕ)) = (1 + √5) / 4 := by exact_mod_cast Real.cos_pi_div_five
  rw [h4] at h
  have h2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg _
  have h5 : 4 / 5 ≤ (1 + √5) / 4 := by nlinarith
  exact h5.trans h

lemma lam_lt (hl : 4 ≤ l) : lam l < 1 := cos_lt (by omega)
lemma gam_lt (hm : 5 ≤ m) : gam m < 1 := cos_lt (by omega)

abbrev V := Fin 3 → ℝ

variable (hl hm) in
/-- the form -/
noncomputable abbrev BB (v w : V) : ℝ := B (triM l m hl hm) v w

lemma B3 (v w : V) : BB hl hm v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2
    - 1 / 2 * (v 0 * w 1 + v 1 * w 0) - gam m * (v 1 * w 2 + v 2 * w 1)
    - lam l * (v 0 * w 2 + v 2 * w 0) := by
  have h3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  simp [BB, B, Fin.sum_univ_three, gr, triM, h3, lam, gam]
  ring

lemma e0 : e (0 : Fin 3) = ![1, 0, 0] := by ext i; fin_cases i <;> simp [e]
lemma e1 : e (1 : Fin 3) = ![0, 1, 0] := by ext i; fin_cases i <;> simp [e]
lemma e2 : e (2 : Fin 3) = ![0, 0, 1] := by ext i; fin_cases i <;> simp [e]

lemma Be0 (v : V) : BB hl hm v (e 0) = v 0 - 1 / 2 * v 1 - lam l * v 2 := by
  rw [B3, e0]; simp
lemma Be1 (v : V) : BB hl hm v (e 1) = v 1 - 1 / 2 * v 0 - gam m * v 2 := by
  rw [B3, e1]; simp
lemma Be2 (v : V) : BB hl hm v (e 2) = v 2 - lam l * v 0 - gam m * v 1 := by
  rw [B3, e2]; simp; ring

lemma σ0 (v : V) : σ (triM l m hl hm) 0 v = ![-v 0 + v 1 + 2 * lam l * v 2, v 1, v 2] := by
  rw [σ_apply, show B (triM l m hl hm) v (e 0) = _ from Be0 v, e0]
  ext i; fin_cases i <;> simp <;> ring
lemma σ1 (v : V) : σ (triM l m hl hm) 1 v = ![v 0, -v 1 + v 0 + 2 * gam m * v 2, v 2] := by
  rw [σ_apply, show B (triM l m hl hm) v (e 1) = _ from Be1 v, e1]
  ext i; fin_cases i <;> simp <;> ring
lemma σ2 (v : V) :
    σ (triM l m hl hm) 2 v = ![v 0, v 1, -v 2 + 2 * lam l * v 0 + 2 * gam m * v 1] := by
  rw [σ_apply, show B (triM l m hl hm) v (e 2) = _ from Be2 v, e2]
  ext i; fin_cases i <;> simp <;> ring

/-- the coefficients of the vertex `q` of the triangle fixed by `b` and `c` -/
noncomputable def mu (l m : ℕ) : ℝ := (1 / 2 + gam m * lam l) / (1 - gam m ^ 2)
noncomputable def nu (l m : ℕ) : ℝ := (lam l + gam m / 2) / (1 - gam m ^ 2)
noncomputable def q (l m : ℕ) : V := ![1, mu l m, nu l m]
noncomputable def kap (l m : ℕ) : ℝ := (1 / 4 + lam l ^ 2 + lam l * gam m) / (1 - gam m ^ 2) - 1

lemma gden (hm : 5 ≤ m) : 0 < 1 - gam m ^ 2 := by nlinarith [gam_ge hm, gam_lt hm]
lemma mu_eq (hm : 5 ≤ m) : mu l m = 1 / 2 + gam m * nu l m := by
  have := (gden hm).ne'; unfold mu nu; field_simp; ring
lemma nu_eq (hm : 5 ≤ m) : nu l m = lam l + gam m * mu l m := by
  have := (gden hm).ne'; unfold mu nu; field_simp; ring
lemma kap_eq (hm : 5 ≤ m) : kap l m = mu l m / 2 + lam l * nu l m - 1 := by
  have := (gden hm).ne'; unfold kap mu nu; field_simp; ring
lemma mu_gt (hl : 4 ≤ l) (hm : 5 ≤ m) : 1 < mu l m := by
  unfold mu; rw [lt_div_iff₀ (gden hm)]; nlinarith [gam_ge hm, (lam_ge hl).1]
lemma nu_pos (hl : 4 ≤ l) (hm : 5 ≤ m) : 0 < nu l m :=
  div_pos (by linarith [gam_ge hm, (lam_ge hl).1]) (gden hm)
lemma kap_pos (hl : 4 ≤ l) (hm : 5 ≤ m) : 0 < kap l m := by
  unfold kap; rw [sub_pos, lt_div_iff₀ (gden hm)]; nlinarith [gam_ge hm, (lam_ge hl).1, lam_ge hl]

lemma Bq (v : V) : BB hl hm (q l m) v = -kap l m * v 0 := by
  rw [B3, kap_eq hm]
  have h1 := mu_eq (l := l) hm
  have h2 := nu_eq (l := l) hm
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (v 1) * h1 + (v 2) * h2

lemma Ch_q : Ch (triM l m hl hm) (q l m) := by
  intro i
  have := Bq (hl := hl) (hm := hm) (e i)
  rw [show B (triM l m hl hm) (q l m) (e i) = _ from this]
  have hk := kap_pos hl hm
  fin_cases i <;> simp [e]
  exact hk.le

/-! ### Cauchy's inequality, for vectors inside the cone -/

/-- the form on the plane of `b` and `c` -/
noncomputable def Q (g : ℝ) (x y x' y' : ℝ) : ℝ := x * x' + y * y' - g * (x * y' + y * x')

lemma Q_nonneg {g : ℝ} (h1 : g < 1) (h0 : 0 ≤ g) (x y : ℝ) : 0 ≤ Q g x y x y := by
  unfold Q; nlinarith [mul_nonneg h0 (sq_nonneg (x - y)), mul_nonneg (sub_nonneg.2 h1.le) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

lemma Q_cs {g : ℝ} (h1 : g < 1) (h0 : 0 ≤ g) (x y x' y' : ℝ) :
    Q g x y x' y' ^ 2 ≤ Q g x y x y * Q g x' y' x' y' := by
  have : Q g x y x y * Q g x' y' x' y' - Q g x y x' y' ^ 2 = (1 - g ^ 2) * (x * y' - y * x') ^ 2 := by
    unfold Q; ring
  have h : 0 ≤ 1 - g ^ 2 := by nlinarith
  nlinarith [mul_nonneg h (sq_nonneg (x * y' - y * x'))]

lemma B_split (v w : V) : BB hl hm v w = -kap l m * (v 0 * w 0) +
    Q (gam m) (v 1 - mu l m * v 0) (v 2 - nu l m * v 0) (w 1 - mu l m * w 0) (w 2 - nu l m * w 0) := by
  rw [B3, kap_eq hm]
  have h1 := mu_eq (l := l) hm
  have h2 := nu_eq (l := l) hm
  unfold Q
  linear_combination (w 1 * v 0 + v 1 * w 0 - mu l m * v 0 * w 0) * h1 +
    (w 2 * v 0 + v 2 * w 0 - nu l m * v 0 * w 0) * h2

/-- Two vectors in the same half of the cone. -/
lemma cone {w u : V} (hw : BB hl hm w w ≤ 0) (hw0 : 0 < w 0) (hu : BB hl hm u u < 0) (hu0 : 0 < u 0) :
    BB hl hm w u < 0 := by
  rw [B_split] at hw hu ⊢
  have hg0 : 0 ≤ gam m := by linarith [gam_ge hm]
  have hk := kap_pos hl hm
  have hcs := Q_cs (gam_lt hm) hg0 (w 1 - mu l m * w 0) (w 2 - nu l m * w 0) (u 1 - mu l m * u 0) (u 2 - nu l m * u 0)
  have n1 := Q_nonneg (gam_lt hm) hg0 (w 1 - mu l m * w 0) (w 2 - nu l m * w 0)
  have n2 := Q_nonneg (gam_lt hm) hg0 (u 1 - mu l m * u 0) (u 2 - nu l m * u 0)
  set A := Q (gam m) (w 1 - mu l m * w 0) (w 2 - nu l m * w 0) (w 1 - mu l m * w 0) (w 2 - nu l m * w 0)
  set A' := Q (gam m) (u 1 - mu l m * u 0) (u 2 - nu l m * u 0) (u 1 - mu l m * u 0) (u 2 - nu l m * u 0)
  set s := Q (gam m) (w 1 - mu l m * w 0) (w 2 - nu l m * w 0) (u 1 - mu l m * u 0) (u 2 - nu l m * u 0)
  have p : 0 < kap l m * (w 0 * u 0) := by positivity
  have a1 : A ≤ kap l m * (w 0 * w 0) := by linarith
  have a2 : A' < kap l m * (u 0 * u 0) := by linarith
  have a3 : A * A' < (kap l m * (w 0 * u 0)) ^ 2 := by
    calc A * A' ≤ kap l m * (w 0 * w 0) * A' := mul_le_mul_of_nonneg_right a1 n2
      _ < kap l m * (w 0 * w 0) * (kap l m * (u 0 * u 0)) := mul_lt_mul_of_pos_left a2 (by positivity)
      _ = _ := by ring
  have := abs_lt_of_sq_lt_sq (hcs.trans_lt a3) p.le
  linarith [(abs_lt.1 this).2]

/-- The reversed inequality. -/
lemma rev_cs {X Y : V} (hX : BB hl hm X X ≤ 0) :
    BB hl hm X X * BB hl hm Y Y ≤ BB hl hm X Y ^ 2 := by
  have hg0 : 0 ≤ gam m := by linarith [gam_ge hm]
  have hk := kap_pos hl hm
  have hg := gden hm
  rw [B_split] at hX
  rw [B_split, B_split, B_split]
  generalize X 1 - mu l m * X 0 = p1 at *
  generalize X 2 - nu l m * X 0 = p2 at *
  generalize Y 1 - mu l m * Y 0 = r1 at *
  generalize Y 2 - nu l m * Y 0 = r2 at *
  generalize X 0 = x at *
  generalize Y 0 = y at *
  have key : (Q (gam m) p1 p2 p1 p2 * Q (gam m) r1 r2 r1 r2 - Q (gam m) p1 p2 r1 r2 ^ 2)
      = (1 - gam m ^ 2) * (p1 * r2 - p2 * r1) ^ 2 := by unfold Q; ring
  by_cases hx : x = 0
  · subst hx
    have h0 : Q (gam m) p1 p2 p1 p2 = 0 :=
      le_antisymm (by linarith) (Q_nonneg (gam_lt hm) hg0 _ _)
    have : -kap l m * (0 * 0) + Q (gam m) p1 p2 p1 p2 = 0 := by rw [h0]; ring
    rw [this, zero_mul]; positivity
  have n3 := Q_nonneg (gam_lt hm) hg0 (x * r1 - y * p1) (x * r2 - y * p2)
  have k2 : Q (gam m) p1 p2 p1 p2 * Q (gam m) (x * r1 - y * p1) (x * r2 - y * p2) (x * r1 - y * p1) (x * r2 - y * p2)
      ≥ x ^ 2 * ((1 - gam m ^ 2) * (p1 * r2 - p2 * r1) ^ 2) := by
    have := Q_cs (gam_lt hm) hg0 p1 p2 (x * r1 - y * p1) (x * r2 - y * p2)
    have e : Q (gam m) p1 p2 p1 p2 * Q (gam m) (x * r1 - y * p1) (x * r2 - y * p2) (x * r1 - y * p1) (x * r2 - y * p2)
      - Q (gam m) p1 p2 (x * r1 - y * p1) (x * r2 - y * p2) ^ 2 = x ^ 2 * ((1 - gam m ^ 2) * (p1 * r2 - p2 * r1) ^ 2) := by
      unfold Q; ring
    nlinarith [sq_nonneg (Q (gam m) p1 p2 (x * r1 - y * p1) (x * r2 - y * p2))]
  have hx2 : 0 < x ^ 2 := by positivity
  have k3 : (1 - gam m ^ 2) * (p1 * r2 - p2 * r1) ^ 2 ≤
      kap l m * Q (gam m) (x * r1 - y * p1) (x * r2 - y * p2) (x * r1 - y * p1) (x * r2 - y * p2) := by
    have := mul_le_mul_of_nonneg_right (show Q (gam m) p1 p2 p1 p2 ≤ kap l m * x ^ 2 by nlinarith) n3
    refine le_of_mul_le_mul_left ?_ hx2
    linarith
  have e2 : Q (gam m) (x * r1 - y * p1) (x * r2 - y * p2) (x * r1 - y * p1) (x * r2 - y * p2) =
      x ^ 2 * Q (gam m) r1 r2 r1 r2 + y ^ 2 * Q (gam m) p1 p2 p1 p2 - 2 * x * y * Q (gam m) p1 p2 r1 r2 := by
    unfold Q; ring
  rw [e2] at k3
  nlinarith

/-! ### The group -/

variable {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "a" => cs.simple 0
local notation "b" => cs.simple 1
local notation "c" => cs.simple 2

/-- `D = ⟨b, c⟩` -/
def D : Subgroup W := Subgroup.closure {b, c}

lemma bD : b ∈ D cs := Subgroup.subset_closure (by simp)
lemma cD : c ∈ D cs := Subgroup.subset_closure (by simp)

/-- height of the point `gD` -/
noncomputable def ht (g : W) : ℝ := ρ cs g (q l m) 0

lemma simple_fix {S : Set (Fin 3)} {v : V} (h : ∀ i ∈ S, B (triM l m hl hm) v (e i) = 0) {g : W}
    (hg : g ∈ Subgroup.closure (cs.simple '' S)) : ρ cs g v = v := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; rw [ρ_simple, σ_apply, h i hi]; module
  | one => exact ρ_one cs v
  | mul x y _ _ h1 h2 => rw [ρ_mul, h2, h1]
  | inv x _ h => conv_lhs => rw [← h, ← ρ_mul, inv_mul_cancel, ρ_one]

lemma D_eq : D cs = Subgroup.closure (cs.simple '' {1, 2}) := by rw [D, Set.image_pair]

lemma D_fix {g : W} (hg : g ∈ D cs) : ρ cs g (q l m) = q l m := by
  refine simple_fix cs (S := {1, 2}) (fun i hi => ?_) (D_eq cs ▸ hg)
  rw [show B (triM l m hl hm) (q l m) (e i) = _ from Bq (e i)]
  rcases hi with rfl | rfl <;> simp [e]

lemma ht_mul_D (g : W) {d : W} (hd : d ∈ D cs) : ht cs (g * d) = ht cs g := by
  unfold ht; rw [ρ_mul, D_fix cs hd]

lemma ht_eq (g : W) : kap l m * ht cs g = -BB hl hm (q l m) (ρ cs g (q l m)) := by
  rw [Bq]; unfold ht; ring

lemma ht_one : ht cs 1 = 1 := by unfold ht; rw [ρ_one]; simp [q]

lemma aq : ρ cs a (q l m) = q l m + (2 * kap l m) • e 0 := by
  rw [ρ_simple, σ_apply, show B (triM l m hl hm) (q l m) (e 0) = _ from Bq (e 0)]
  simp [e]

lemma ht_ge (g : W) : 1 ≤ ht cs g := by
  have := up cs Ch_q g 0
  simpa [ht, q] using this

/-- Every point other than `D` is at least as high as the neighbours of `D`. -/
theorem ht_ge' (g : W) (hg : g ∉ D cs) : 1 + 2 * kap l m ≤ ht cs g := by
  have hk := kap_pos hl hm
  induction g using left_induction cs with
  | h1 => exact absurd (one_mem _) hg
  | hs g s h ih =>
    have hst := step cs Ch_q h
    have hmono : ht cs g ≤ ht cs (cs.simple s * g) := by
      unfold ht
      rw [ρ_mul, ρ_simple, σ_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have he : 0 ≤ (e s : V) 0 := by by_cases hi : 0 = s <;> simp [e, Pi.single_apply, hi]
      nlinarith
    by_cases h' : g ∈ D cs
    · have hs : s = 0 := by
        by_contra h0
        apply hg
        refine mul_mem ?_ h'
        fin_cases s
        exacts [absurd rfl h0, bD cs, cD cs]
      subst hs
      rw [ht_mul_D cs _ h']
      unfold ht; rw [aq]; simp [q, e]
    · exact (ih h').trans hmono

lemma a_notMem : a ∉ D cs := fun h => by
  have h1 := D_fix cs h
  rw [aq] at h1
  have := congrFun h1 0
  have hk := kap_pos hl hm
  simp [e] at this; linarith

/-! ### Directions at a point -/

/-- `val d` measures the angle between the neighbours `aD` and `daD` of `D`. -/
noncomputable def val (d : W) : ℝ := 1 - BB hl hm (e 0) (ρ cs d (e 0))

lemma val_one : val cs 1 = 0 := by
  unfold val; rw [ρ_one, Be0]; simp [e]

lemma ρa (v : V) : ρ cs a v = ![-v 0 + v 1 + 2 * lam l * v 2, v 1, v 2] := by rw [ρ_simple, σ0]
lemma ρb (v : V) : ρ cs b v = ![v 0, -v 1 + v 0 + 2 * gam m * v 2, v 2] := by rw [ρ_simple, σ1]
lemma ρc (v : V) : ρ cs c v = ![v 0, v 1, -v 2 + 2 * lam l * v 0 + 2 * gam m * v 1] := by
  rw [ρ_simple, σ2]

lemma val_eq (d : W) : val cs d = 1 - ρ cs d (e 0) 0 + 1 / 2 * ρ cs d (e 0) 1 + lam l * ρ cs d (e 0) 2 := by
  unfold val; rw [show BB hl hm _ _ = _ from B_symm _ _, show B _ _ _ = _ from Be0 _]; ring

lemma val_b : val cs b = 1 / 2 := by rw [val_eq, ρb]; simp [e]
lemma val_c : val cs c = 2 * lam l ^ 2 := by rw [val_eq, ρc]; simp [e]; ring

lemma D0 {d : W} (hd : d ∈ D cs) (v : V) : ρ cs d v 0 = v 0 := by
  induction hd using Subgroup.closure_induction generalizing v with
  | mem x hx => rcases hx with rfl | rfl <;> simp [ρb, ρc]
  | one => rw [ρ_one]
  | mul x y _ _ h1 h2 => rw [ρ_mul, h1, h2]
  | inv x _ h => rw [← h (ρ cs x⁻¹ v), ← ρ_mul, mul_inv_cancel, ρ_one]

/-- The angles: one step inside a triple, one step across a face, or large. -/
theorem val_cases {d : W} (hd : d ∈ D cs) : d = 1 ∨ d = b ∨ d = c ∨ 2 ≤ val cs d := by
  have hL := lam_ge hl
  have hG := gam_ge hm
  have L0 : 0 < lam l := by linarith
  have LG : 14 / 25 ≤ lam l * gam m := by nlinarith
  induction d using left_induction cs with
  | h1 => exact Or.inl rfl
  | hs g s h ih =>
    -- `s ≠ a`
    have hs0 : s ≠ 0 := by
      rintro rfl
      have h1 : cs.length ((a * g)⁻¹ * a) < cs.length (a * g)⁻¹ := by
        rw [cs.length_inv, ← cs.length_inv]; simpa using h
      have h2 := neg_of_descent cs _ _ h1 0
      rw [D0 cs (inv_mem hd)] at h2
      simp [e] at h2; linarith
    have hsD : cs.simple s ∈ D cs := by
      fin_cases s
      exacts [absurd rfl hs0, bD cs, cD cs]
    have hg : g ∈ D cs := by simpa [← mul_assoc] using mul_mem hsD hd
    have hroot : 0 ≤ ρ cs g⁻¹ (e s) := by
      refine pos_of_ascent cs _ _ ?_
      rw [cs.length_inv, ← cs.length_inv (g⁻¹ * _)]
      simpa using h
    have h0 : (ρ cs g⁻¹ (e s) : V) 0 = 0 := by
      rw [D0 cs (inv_mem hg)]; simp [e, Pi.single_apply, hs0, hs0.symm]
    have hB : BB hl hm (ρ cs g (e 0)) (e s) ≤ 0 := by
      rw [BB, B_ρ_left, B_symm, show B _ _ _ = _ from Be0 _, h0]
      have h1 := hroot 1
      have h2 := hroot 2
      simp only [Pi.zero_apply] at h1 h2
      nlinarith
    have hE : BB hl hm (e 0) (e s) ≤ 0 := by
      fin_cases s
      · exact absurd rfl hs0
      · refine (Be1 _).trans_le ?_; simp [e]
      · refine (Be2 _).trans_le ?_; simp [e]; linarith
    have hmono : val cs g ≤ val cs (cs.simple s * g) := by
      unfold val
      rw [ρ_mul, ρ_simple, σ_apply]
      simp only [BB] at hB hE ⊢
      rw [B_sub', B_smul']
      nlinarith
    rcases ih hg with rfl | rfl | rfl | h2
    · fin_cases s
      · exact absurd rfl hs0
      · simp
      · simp
    · fin_cases s
      · exact absurd rfl hs0
      · simp
      · right; right; right
        rw [val_eq]; simp [ρ_mul, ρb, ρc, e]; nlinarith
    · fin_cases s
      · exact absurd rfl hs0
      · right; right; right
        rw [val_eq]; simp [ρ_mul, ρb, ρc, e]; nlinarith
      · simp
    · right; right; right; linarith

lemma val_ge {d : W} (hd : d ∈ D cs) (h : d ≠ 1) : 1 / 2 ≤ val cs d := by
  rcases val_cases cs hd with h' | rfl | rfl | h'
  · exact absurd h' h
  · rw [val_b]
  · rw [val_c]; linarith [(lam_ge hl).2]
  · linarith

lemma b_ne : b ≠ 1 := fun h => by have := val_b cs; rw [h, val_one] at this; norm_num at this
lemma c_ne : c ≠ 1 := fun h => by
  have := val_c cs; rw [h, val_one] at this; linarith [(lam_ge hl).2]
lemma val_bc : 2 ≤ val cs (b * c) := by
  have hL := lam_ge hl
  have hG := gam_ge hm
  rw [val_eq]; simp [ρ_mul, ρb, ρc, e]; nlinarith

/-- `ρ(gd)(root of a)`: the difference of the heights of `gdaD` and `gD`. -/
lemma ht_nb (g : W) {d : W} (hd : d ∈ D cs) :
    ht cs (g * d * a) = ht cs g + 2 * kap l m * ρ cs (g * d) (e 0) 0 := by
  unfold ht
  rw [ρ_mul, aq, map_add, map_smul]
  have : ρ cs (g * d) (q l m) = ρ cs g (q l m) := by rw [ρ_mul, D_fix cs hd]
  rw [this]; simp

lemma ht_ada (d : W) (hd : d ∈ D cs) : ht cs (a * d * a) = 1 + 4 * kap l m * val cs d := by
  rw [ht_nb cs a hd, ρ_mul, ρa, val_eq]
  simp only [Matrix.cons_val_zero]
  have h1 : ht cs a = 1 + 2 * kap l m := by unfold ht; rw [aq]; simp [q, e]
  have h0 := D0 cs hd (e 0)
  have h2 : (e (0 : Fin 3) : V) 0 = 1 := by simp [e]
  rw [h1, h0, h2]; ring

/-- **Two neighbours that are not higher than a point are next to each other.** -/
theorem down {g d d' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (h : ht cs (g * d * a) ≤ ht cs g)
    (h' : ht cs (g * d' * a) ≤ ht cs g) : d' = d ∨ d' = d * b ∨ d' = d * c := by
  have hk := kap_pos hl hm
  rw [ht_nb cs g hd] at h
  rw [ht_nb cs g hd'] at h'
  have r1 : ρ cs (g * d) (e 0) 0 ≤ 0 := by nlinarith
  have r2 : ρ cs (g * d') (e 0) 0 ≤ 0 := by nlinarith
  have hdd : d⁻¹ * d' ∈ D cs := mul_mem (inv_mem hd) hd'
  have key : ¬ 2 ≤ val cs (d⁻¹ * d') := by
    intro hv
    set u := ρ cs g⁻¹ (q l m) with hu
    set w := ρ cs d (e 0) + ρ cs d' (e 0) with hw
    have e00 : (e (0 : Fin 3) : V) 0 = 1 := by simp [e]
    have w0 : w 0 = 2 := by rw [hw, Pi.add_apply, D0 cs hd, D0 cs hd', e00]; norm_num
    have hww : BB hl hm w w ≤ 0 := by
      have x1 : BB hl hm (ρ cs d (e 0)) (ρ cs d (e 0)) = 1 := by
        rw [BB, B_ρ, show B _ _ _ = _ from Be0 _]; simp [e]
      have x2 : BB hl hm (ρ cs d' (e 0)) (ρ cs d' (e 0)) = 1 := by
        rw [BB, B_ρ, show B _ _ _ = _ from Be0 _]; simp [e]
      have x3 : BB hl hm (ρ cs d (e 0)) (ρ cs d' (e 0)) = 1 - val cs (d⁻¹ * d') := by
        unfold val; rw [BB, B_ρ_left, ← ρ_mul]; ring
      have x4 : BB hl hm (ρ cs d' (e 0)) (ρ cs d (e 0)) = 1 - val cs (d⁻¹ * d') := by
        rw [← x3]; exact B_symm _ _
      simp only [BB] at *
      rw [hw, B_add, B_add', B_add', x1, x2, x3, x4]; linarith
    have huu : BB hl hm u u < 0 := by
      rw [hu, BB, B_ρ, show B _ _ _ = _ from Bq _]; simp [q]; exact hk
    have hu0 : 0 < u 0 := lt_of_lt_of_le one_pos (ht_ge cs g⁻¹)
    have := cone hww (by rw [w0]; norm_num) huu hu0
    have y : ∀ x, BB hl hm (ρ cs x (e 0)) u = -kap l m * ρ cs (g * x) (e 0) 0 := fun x => by
      rw [hu, ← Bq, BB, B_symm, B_ρ_left, inv_inv, ← ρ_mul]
    have z : BB hl hm w u = BB hl hm (ρ cs d (e 0)) u + BB hl hm (ρ cs d' (e 0)) u := B_add _ _ _
    rw [z, y, y] at this
    nlinarith
  rcases val_cases cs hdd with h1 | h1 | h1 | h1
  · left; exact (inv_mul_eq_one.1 h1).symm
  · right; left; rw [← h1]; group
  · right; right; rw [← h1]; group
  · exact absurd h1 key

/-- An element of `D` that fixes the point `aD` is trivial. -/
lemma fix_aD {d : W} (hd : d ∈ D cs) (h : a * d * a ∈ D cs) : d = 1 := by
  by_contra h1
  have := val_ge cs hd h1
  have h2 := ht_ada cs d hd
  rw [show a * d * a = 1 * (a * d * a) by simp, ht_mul_D cs 1 h, ht_one] at h2
  nlinarith [kap_pos hl hm]

/-- Two ways with two steps to the same point: the two angles cannot both be large. -/
lemma steps_le {d d' δ δ' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hδ : δ ∈ D cs) (hδ' : δ' ∈ D cs)
    (h0 : 0 ≤ val cs δ) (h : (d * a * δ * a)⁻¹ * (d' * a * δ' * a) ∈ D cs) :
    (1 + 2 * kap l m * val cs δ) * (1 + 2 * kap l m * val cs (d⁻¹ * d')) ≤ (1 + 2 * kap l m) ^ 2 := by
  have hk := kap_pos hl hm
  have hw : d⁻¹ * d' ∈ D cs := mul_mem (inv_mem hd) hd'
  set w := d⁻¹ * d' with hwdef
  set u := ρ cs (a * δ * a) (q l m) with hu
  have hu' : u = ρ cs (w * a * δ' * a) (q l m) := by
    have : w * a * δ' * a = a * δ * a * ((d * a * δ * a)⁻¹ * (d' * a * δ' * a)) := by
      rw [hwdef]; simp only [mul_inv_rev]; group
    rw [this, ρ_mul cs (a * δ * a), D_fix cs h]
  have hq : BB hl hm (q l m) (q l m) = -kap l m := by rw [Bq]; simp [q]
  -- a neighbour
  have nb : ∀ x ∈ D cs, BB hl hm (q l m) (ρ cs (x * a) (q l m)) = -kap l m * (1 + 2 * kap l m) := by
    intro x hx
    rw [Bq, ρ_mul, D0 cs hx, aq]; simp [q, e]
  have g1 : BB hl hm u (ρ cs a (q l m)) = -kap l m * (1 + 2 * kap l m) := by
    rw [hu, BB, ρ_mul, ρ_mul, B_ρ, ← ρ_mul, B_symm]; exact nb δ hδ
  have g2 : BB hl hm u (ρ cs (w * a) (q l m)) = -kap l m * (1 + 2 * kap l m) := by
    rw [hu', BB, show w * a * δ' * a = (w * a) * (δ' * a) by group, ρ_mul cs (w * a), B_ρ, B_symm]
    exact nb δ' hδ'
  have g3 : BB hl hm (q l m) (ρ cs a (q l m)) = -kap l m * (1 + 2 * kap l m) := by
    have := nb 1 (one_mem _); rwa [one_mul] at this
  have g4 := nb w hw
  have g5 : BB hl hm (q l m) u = -kap l m * (1 + 4 * kap l m * val cs δ) := by
    rw [← ht_ada cs δ hδ, Bq]; rfl
  have g6 : BB hl hm (ρ cs a (q l m)) (ρ cs (w * a) (q l m)) = -kap l m * (1 + 4 * kap l m * val cs w) := by
    rw [← ht_ada cs w hw, BB, B_ρ_left, ← ρ_mul, cs.inv_simple, ← mul_assoc,
      show B _ _ _ = _ from Bq _]; rfl
  have uu : BB hl hm u u = -kap l m := by rw [hu, BB, B_ρ]; exact hq
  have pp : ∀ x, BB hl hm (ρ cs x (q l m)) (ρ cs x (q l m)) = -kap l m := fun x => by
    rw [BB, B_ρ]; exact hq
  have p1 := pp a
  have p2 := pp (w * a)
  have cs' := rev_cs (hl := hl) (hm := hm) (X := q l m + u) (Y := ρ cs a (q l m) + ρ cs (w * a) (q l m))
  simp only [BB] at *
  simp only [B_add, B_add', hq, uu, p1, p2, g1, g2, g3, g4, g5, g6, B_symm u (q l m),
    B_symm (ρ cs (w * a) (q l m)) (ρ cs a (q l m))] at cs'
  have := cs' (by nlinarith [mul_pos hk hk, mul_nonneg (mul_pos hk hk).le h0])
  have hk2 := mul_pos hk hk
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (kap l m * kap l m) by positivity)
  nlinarith

/-- two ways with the same first step -/
lemma steps_tail {d d' δ δ' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hδ : δ ∈ D cs) (hδ' : δ' ∈ D cs)
    (h : (d * a * δ * a)⁻¹ * (d' * a * δ' * a) ∈ D cs) (key : d⁻¹ * d' = 1) : d' = d ∧ δ' = δ := by
  have hdd : d' = d := (inv_mul_eq_one.1 key).symm
  refine ⟨hdd, ?_⟩
  subst hdd
  have : a * (δ⁻¹ * δ') * a ∈ D cs := by
    convert h using 1
    simp only [mul_inv_rev, cs.inv_simple, mul_assoc, inv_mul_cancel_left,
      cs.simple_mul_simple_cancel_left]
  exact (inv_mul_eq_one.1 (fix_aD cs (mul_mem (inv_mem hδ) hδ') this)).symm

/-- **No two short ways to a point at distance 2**, except around a face. -/
theorem two_steps {d d' δ δ' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hδ : δ ∈ D cs) (hδ' : δ' ∈ D cs)
    (h2 : 2 ≤ val cs δ) (h : (d * a * δ * a)⁻¹ * (d' * a * δ' * a) ∈ D cs) : d' = d ∧ δ' = δ := by
  have hk := kap_pos hl hm
  have hw : d⁻¹ * d' ∈ D cs := mul_mem (inv_mem hd) hd'
  have key : d⁻¹ * d' = 1 := by
    by_contra h1
    have v1 := val_ge cs hw h1
    have := steps_le cs hd hd' hδ hδ' (by linarith) h
    set w := d⁻¹ * d'
    have t1 : 1 + 4 * kap l m ≤ 1 + 2 * kap l m * val cs δ := by nlinarith
    have t2 : 1 + kap l m ≤ 1 + 2 * kap l m * val cs w := by nlinarith
    have := mul_le_mul t1 t2 (by positivity) (by linarith)
    nlinarith
  exact steps_tail cs hd hd' hδ hδ' h key

/-- The same with `5 ≤ l`: only the ways around a triple are left out. -/
theorem two_steps' (h5 : 5 ≤ l) {d d' δ δ' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hδ : δ ∈ D cs) (hδ' : δ' ∈ D cs)
    (h1 : δ ≠ 1) (h2 : δ ≠ b) (h : (d * a * δ * a)⁻¹ * (d' * a * δ' * a) ∈ D cs) :
    d' = d ∧ δ' = δ := by
  rcases val_cases cs hδ with h' | h' | h' | h'
  · exact absurd h' h1
  · exact absurd h' h2
  swap
  · exact two_steps cs hd hd' hδ hδ' h' h
  subst h'
  have hk := kap_pos hl hm
  have hL := lam_ge hl
  have hG := gam_ge hm
  have hw : d⁻¹ * d' ∈ D cs := mul_mem (inv_mem hd) hd'
  have h8 : 4 / 5 ≤ lam l := gam_ge h5
  have vc := val_c cs
  have vc' : 32 / 25 ≤ val cs c := by rw [vc]; nlinarith
  refine steps_tail cs hd hd' hδ hδ' h ?_
  have hle := steps_le cs hd hd' hδ hδ' (by linarith) h
  have t1 : 1 + 64 / 25 * kap l m ≤ 1 + 2 * kap l m * val cs c := by nlinarith
  have big : ∀ v : ℝ, 32 / 25 ≤ v → (1 + 2 * kap l m * val cs c) * (1 + 2 * kap l m * v) ≤ (1 + 2 * kap l m) ^ 2 → False := by
    intro v hv hle
    have t2 : 1 + 64 / 25 * kap l m ≤ 1 + 2 * kap l m * v := by nlinarith
    have := mul_le_mul t1 t2 (by positivity) (by linarith)
    nlinarith
  rcases val_cases cs hw with h' | h' | h' | h'
  · exact h'
  · exfalso
    -- the heights of the two ends agree, so `δ' = c`
    have e1 : ht cs (a * c * a) = ht cs (a * δ' * a) := by
      have e2 : d' * a * δ' * a = d * a * c * a * ((d * a * c * a)⁻¹ * (d' * a * δ' * a)) := by group
      have e3 : ∀ x ∈ D cs, ∀ y, ht cs (x * a * y * a) = ht cs (a * y * a) := fun x hx y => by
        rw [show x * a * y * a = x * (a * y * a) by group]; unfold ht; rw [ρ_mul, D0 cs hx]
      rw [← e3 d hd, ← e3 d' hd', e2, ht_mul_D cs _ h]
    rw [ht_ada cs c hδ, ht_ada cs δ' hδ'] at e1
    have e4 : val cs c = val cs δ' := by
      refine mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hk).ne' ?_; linarith
    have e5 : δ' = c := by
      rcases val_cases cs hδ' with h'' | h'' | h'' | h''
      · rw [h'', val_one] at e4; linarith
      · rw [h'', val_b] at e4; linarith
      · exact h''
      · have := lam_lt hl; rw [← e4, vc] at h''; nlinarith
    rw [e5] at h
    have e6 : (d * a * c * a)⁻¹ * (d' * a * c * a) = a * c * a * b * a * c * a := by
      rw [show (d * a * c * a)⁻¹ * (d' * a * c * a) = a⁻¹ * c⁻¹ * a⁻¹ * (d⁻¹ * d') * a * c * a by group, h']
      simp only [cs.inv_simple]
    rw [e6] at h
    have e7 : ht cs (a * c * a * b * a * c * a) = 1 := by
      have := ht_mul_D cs 1 h; rwa [one_mul, ht_one] at this
    have m1 := mu_eq (l := l) hm
    have m2 := nu_eq (l := l) hm
    have m3 := kap_eq (l := l) hm
    have e8 : ht cs (a * c * a * b * a * c * a) = 1 + 32 * kap l m * (lam l ^ 2 + gam m * lam l) ^ 2 := by
      set s := lam l ^ 2 + gam m * lam l with hs
      set k := kap l m
      have stA : ∀ x y z : ℝ, ρ cs a ![1 + k * x, mu l m + k * y, nu l m + k * z] =
          ![1 + k * (-x + y + 2 * lam l * z + 2), mu l m + k * y, nu l m + k * z] := fun x y z => by
        rw [ρa]; ext i; fin_cases i <;> simp
        linear_combination (-2) * m3
      have stB : ∀ x y z : ℝ, ρ cs b ![1 + k * x, mu l m + k * y, nu l m + k * z] =
          ![1 + k * x, mu l m + k * (-y + x + 2 * gam m * z), nu l m + k * z] := fun x y z => by
        rw [ρb]; ext i; fin_cases i <;> simp
        linear_combination (-2) * m1
      have stC : ∀ x y z : ℝ, ρ cs c ![1 + k * x, mu l m + k * y, nu l m + k * z] =
          ![1 + k * x, mu l m + k * y, nu l m + k * (-z + 2 * lam l * x + 2 * gam m * y)] := fun x y z => by
        rw [ρc]; ext i; fin_cases i <;> simp
        linear_combination (-2) * m2
      have a0 : q l m = ![1 + k * 0, mu l m + k * 0, nu l m + k * 0] := by ext i; fin_cases i <;> simp [q]
      unfold ht
      simp only [ρ_mul]
      rw [a0, stA, stC, stA, stB, stA, stC, stA]
      simp only [Matrix.cons_val_zero, hs]; ring
    have s1 : 1 ≤ lam l ^ 2 + gam m * lam l := by nlinarith
    rw [e8] at e7
    nlinarith [mul_pos hk (show (0 : ℝ) < (lam l ^ 2 + gam m * lam l) ^ 2 by positivity)]
  · exfalso; rw [h'] at hle; exact big _ vc' hle
  · exfalso; exact big _ (by linarith) hle

end Tiling
