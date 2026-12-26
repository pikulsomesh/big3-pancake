import HardCase.Dense3

/-! Theorem W3 of `lovasz/WIDER.md`: 3 × 3 matrices modulo every large `q` prime to a fixed `q₀`. -/

namespace HardCase.W3

open HardCase Matrix
open Classical

section Mat
variable (R : Type*) [CommRing R]

/-- the matrix of `a` -/
def A : Matrix (Fin 3) (Fin 3) R := !![-1, 1, 1; 0, 1, 0; 0, 0, 1]
/-- the matrix of `b` -/
def B : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 1, -1, 2; 0, 0, 1]
/-- the matrix of `c` -/
def C : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, 0; 4, 2, -1]

lemma one3 : (1 : Matrix (Fin 3) (Fin 3) R) = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := Matrix.one_fin_three

lemma AA : A R * A R = 1 := by rw [one3]; unfold A; mat3
lemma BB : B R * B R = 1 := by rw [one3]; unfold B; mat3
lemma CC : C R * C R = 1 := by rw [one3]; unfold C; mat3

/-- `a` -/
def a : (Matrix (Fin 3) (Fin 3) R)ˣ := ⟨A R, A R, AA R, AA R⟩
/-- `b` -/
def b : (Matrix (Fin 3) (Fin 3) R)ˣ := ⟨B R, B R, BB R, BB R⟩
/-- `c` -/
def c : (Matrix (Fin 3) (Fin 3) R)ˣ := ⟨C R, C R, CC R, CC R⟩

variable {R}

/-- `(bc)ᶻ` -/
def U (z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; z * (5 * z + 4), 2 * z + 1, -2 * z; z * (5 * z - 1), 2 * z, 1 - 2 * z]
/-- `(ac)ᶻ` -/
def T (z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![2 * z + 1, z * (2 * z + 1), -z; 0, 1, 0; 4 * z, 2 * z * (2 * z - 1), 1 - 2 * z]

lemma U_mul (x y : R) : U x * U y = U (x + y) := by unfold U; mat3
lemma U_zero : U (0 : R) = 1 := by rw [one3]; unfold U; apply mk3 <;> ring
lemma U_one : B R * C R = U 1 := by unfold U B C; mat3
lemma U_B (x : R) : B R * U x = U (-x) * B R := by unfold U B; mat3
lemma T_mul (x y : R) : T x * T y = T (x + y) := by unfold T; mat3
lemma T_zero : T (0 : R) = 1 := by rw [one3]; unfold T; apply mk3 <;> ring
lemma T_one : A R * C R = T 1 := by unfold T A C; mat3

lemma bc_pow (k : ℕ) : ((b R * c R) ^ k).1 = U (k : R) := by
  induction k with
  | zero => simp [U_zero]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih, Units.val_mul, show (b R).1 * (c R).1 = U 1 from U_one, U_mul]
    push_cast; rfl

lemma ac_pow (k : ℕ) : ((a R * c R) ^ k).1 = T (k : R) := by
  induction k with
  | zero => simp [T_zero]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih, Units.val_mul, show (a R).1 * (c R).1 = T 1 from T_one, T_mul]
    push_cast; rfl

lemma U_map {R' : Type*} [CommRing R'] (φ : R →+* R') (x : R) : (U x).map φ = U (φ x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, map_ofNat]
lemma A_map {R' : Type*} [CommRing R'] (φ : R →+* R') : (A R).map φ = A R' := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A]

end Mat

/-! ### Zariski density -/

/-- `ab` as an element of `SL₃(ℤ)` -/
def wZ : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![0, -1, 3; 1, -1, 2; 0, 0, 1], by simp [det_fin_three]⟩
/-- `ba` -/
def wI : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![-1, 1, 1; -1, 0, 3; 0, 0, 1], by simp [det_fin_three]⟩
/-- `ac` as an element of `SL₃(ℤ)` -/
def cZ : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![3, 3, -1; 0, 1, 0; 4, 2, -1], by simp [det_fin_three]⟩
/-- `ca` -/
def cI : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![-1, 1, 1; 0, 1, 0; -4, 6, 3], by simp [det_fin_three]⟩

lemma wZ3 : wZ ^ 3 = 1 := by decide
lemma wZ_inv : wZ⁻¹ = wI := inv_eq_of_mul_eq_one_right (by decide)
lemma cZ_inv : cZ⁻¹ = cI := inv_eq_of_mul_eq_one_right (by decide)

lemma wZ_val : wZ.1 = A ℤ * B ℤ := by unfold wZ A B; mat3
lemma cZ_val : cZ.1 = A ℤ * C ℤ := by unfold cZ A C; mat3

/-- the group that the `tⱼ` generate -/
local notation "Γ₀" => Subgroup.closure (wset wZ cZ : Set (SpecialLinearGroup (Fin 3) ℤ))

lemma pow1 (n : ℕ) : ((wZ⁻¹ * cZ) ^ n).1 = U (n : ℤ) := by
  induction n with
  | zero => simp [U_zero]
  | succ k ih =>
    have : (wZ⁻¹ * cZ).1 = U (1 : ℤ) := by
      rw [wZ_inv, SpecialLinearGroup.coe_mul]; unfold wI cZ U; mat3
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih, this, U_mul]; push_cast; rfl

lemma pow2 (n : ℕ) : ((wZ * cZ⁻¹) ^ n).1 = A ℤ * U (n : ℤ) * A ℤ := by
  induction n with
  | zero => simp [U_zero, AA]
  | succ k ih =>
    have : (wZ * cZ⁻¹).1 = A ℤ * U (1 : ℤ) * A ℤ := by
      rw [cZ_inv, SpecialLinearGroup.coe_mul]; unfold wZ cI U A; mat3
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih, this]
    calc A ℤ * U (k : ℤ) * A ℤ * (A ℤ * U 1 * A ℤ) = A ℤ * U (k : ℤ) * (A ℤ * A ℤ) * U 1 * A ℤ := by
          simp only [mul_assoc]
      _ = _ := by rw [AA, mul_one, mul_assoc (A ℤ), U_mul]; push_cast; rfl

lemma wt1 (z : ℂ) : Wt Γ₀ (U z) := by
  have := Wt.of_nat (Γ := Γ₀) (U (Polynomial.X : Polynomial ℂ)) (fun n =>
    ⟨_, Subgroup.pow_mem _ (wset_core wZ3).1 n, by
      rw [pow1]
      change (U (n : ℤ)).map (Int.castRingHom ℂ) = (U _).map (Polynomial.evalRingHom (n : ℂ))
      rw [U_map, U_map]; simp⟩) z
  change Wt Γ₀ ((U _).map (Polynomial.evalRingHom z)) at this
  rw [U_map] at this
  simpa using this

lemma V_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (x : R) :
    (A R * U x * A R).map φ = A R' * U (φ x) * A R' := by
  rw [Matrix.map_mul, Matrix.map_mul, A_map, U_map]

lemma wt2 (z : ℂ) : Wt Γ₀ (A ℂ * U z * A ℂ) := by
  have h (y : ℂ) : (A (Polynomial ℂ) * U Polynomial.X * A (Polynomial ℂ)).map (Polynomial.eval y) =
      A ℂ * U y * A ℂ := by
    have := V_map (Polynomial.evalRingHom y) Polynomial.X
    rwa [Polynomial.coe_evalRingHom, Polynomial.eval_X] at this
  rw [← h]
  refine Wt.of_nat _ (fun n => ⟨_, Subgroup.pow_mem _ (wset_core wZ3).2.1 n, ?_⟩) z
  rw [pow2, h]
  have := V_map (Int.castRingHom ℂ) (n : ℤ)
  rwa [map_natCast] at this

/-- `(bc)^{1/s} · a (bc)^{t s⁴} a · (bc)^{-1/s}`, with polynomial entries -/
def M {R : Type*} [CommRing R] (s t : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-10*s^8*t^2 - 30*s^7*t^2 + 100*s^6*t^2 - 3*s^4*t - 29*s^3*t + 30*s^2*t + 1,
     s^3*t*(10*s^5*t - 40*s^4*t + 7*s - 12), s^3*t*(10*s^5*t + 40*s^4*t - s + 12);
     -t*(5*s^8*t + 55*s^7*t + 120*s^6*t - 250*s^5*t - 500*s^4*t + 4*s^4 + 44*s^3 + 121*s^2 - 75*s - 150),
     5*s^8*t^2 + 20*s^7*t^2 - 110*s^6*t^2 - 200*s^5*t^2 + 6*s^4*t + 22*s^3*t - 53*s^2*t - 60*s*t + 1,
     s*t*(5*s^7*t + 60*s^6*t + 210*s^5*t + 200*s^4*t + 2*s^3 + 22*s^2 + 83*s + 60);
     -t*(5*s^8*t + 5*s^7*t - 30*s^6*t + 250*s^5*t - 500*s^4*t - s^4 + 14*s^3 + 26*s^2 + 75*s - 150),
     s*t*(5*s^7*t - 30*s^6*t + 90*s^5*t - 200*s^4*t + s^3 + 7*s^2 + 7*s - 60),
     5*s^8*t^2 + 10*s^7*t^2 + 10*s^6*t^2 + 200*s^5*t^2 - 3*s^4*t + 7*s^3*t + 23*s^2*t + 60*s*t + 1]

lemma M_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (s t : R) :
    (M s t).map φ = M (φ s) (φ t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, map_ofNat]

lemma M_eq {s : ℂ} (hs : s ≠ 0) (t : ℂ) :
    U (1 / s) * (A ℂ * U (t * s ^ 4) * A ℂ) * U (-(1 / s)) = M s t := by
  have e : s * (1 / s) = 1 := by field_simp
  generalize 1 / s = r at e
  unfold U A M
  simp only [Matrix.mul_fin_three]
  apply mk3 <;> grind

/-- The transvections `1 + t (e₂ + e₃) e₁ᵀ`. -/
lemma wt3 (t : ℂ) : Wt Γ₀ !![1, 0, 0; t, 1, 0; t, 0, 1] := by
  have hmap : ∀ s : ℂ, (M (Polynomial.X : Polynomial ℂ) (Polynomial.C (t / 150))).map
      (Polynomial.eval s) = M s (t / 150) := by
    intro s
    have := M_map (Polynomial.evalRingHom s) Polynomial.X (Polynomial.C (t / 150))
    rwa [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at this
  have := Wt.family (Γ := Γ₀) (M (Polynomial.X : Polynomial ℂ) (Polynomial.C (t / 150)))
    (S := {0}ᶜ) (Set.finite_singleton _).infinite_compl (fun s hs => by
      rw [hmap, ← M_eq hs]
      exact ((wt1 _).mul (wt2 _)).mul (wt1 _)) 0
  rw [hmap] at this
  convert this using 1
  unfold M; apply mk3 <;> ring

/-- the basis `e₁, e₂ + e₃, e₂ - e₃` -/
def Q : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 1; 0, 1, -1]
/-- its inverse -/
noncomputable def Qi : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1/2, 1/2; 0, 1/2, -1/2]
lemma QiQ : Qi * Q = 1 := by rw [one3]; unfold Q Qi; mat3
lemma QQi : Q * Qi = 1 := by rw [one3]; unfold Q Qi; mat3

lemma cast3 (a b c d e f g h i : ℤ) : (!![a, b, c; d, e, f; g, h, i]).map (Int.cast : ℤ → ℂ) =
    !![(a : ℂ), (b : ℂ), (c : ℂ); (d : ℂ), (e : ℂ), (f : ℂ); (g : ℂ), (h : ℂ), (i : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma dense : ZariskiDense Γ₀ := by
  refine dense_of_inV fun g => ?_
  have hn := wset_normal (w := wZ) (C := cZ) wZ3
  have key := generate (fun x => Wt Γ₀ (Q * x * Qi)) (by rw [mul_one, QQi]; exact Wt.one)
    (fun x y hx hy => by
      have := hx.mul hy
      rwa [show Q * x * Qi * (Q * y * Qi) = Q * (x * (Qi * Q) * y) * Qi by simp only [mul_assoc],
        QiQ, mul_one] at this)
    (fun t => by
      convert wt3 t using 1
      unfold Q Qi; mat3)
    (fun t => by
      have := (wt3 t).conj (g := wZ) (fun γ h => (hn γ h).1.1) (fun γ h => (hn γ h).1.2)
      rw [wZ_inv] at this
      convert this using 1
      unfold Q Qi wZ wI; simp only [cast3]; push_cast; mat3)
    (fun t => by
      have := (wt3 t).conj (g := cZ⁻¹) (fun γ h => by simpa using (hn γ h).2.2)
        (fun γ h => by simpa using (hn γ h).2.1)
      rw [inv_inv, cZ_inv] at this
      convert this using 1
      unfold Q Qi cZ cI; simp only [cast3]; push_cast; mat3)
    (Qi * g.1 * Q) (by
      rw [det_mul_right_comm, QiQ, one_mul]; exact g.2)
  have h1 := key 1 InV.one
  rwa [one_mul, show Q * (Qi * g.1 * Q) * Qi = Q * Qi * g.1 * (Q * Qi) by simp only [mul_assoc],
    QQi, one_mul, mul_one] at h1

variable {q : ℕ}

lemma toGL_w : SpecialLinearGroup.toGL (red 3 q wZ) = a (ZMod q) * b (ZMod q) := by
  apply Units.ext
  rw [Units.val_mul]
  change _ = A (ZMod q) * B (ZMod q)
  have : A (ZMod q) * B (ZMod q) = !![0, -1, 3; 1, -1, 2; 0, 0, 1] := by unfold A B; mat3
  rw [this]
  ext i j; rw [toGL_red]; fin_cases i <;> fin_cases j <;> simp [wZ]
lemma toGL_c : SpecialLinearGroup.toGL (red 3 q cZ) = a (ZMod q) * c (ZMod q) := by
  apply Units.ext
  rw [Units.val_mul]
  change _ = A (ZMod q) * C (ZMod q)
  have : A (ZMod q) * C (ZMod q) = !![3, 3, -1; 0, 1, 0; 4, 2, -1] := by unfold A C; mat3
  rw [this]
  ext i j; rw [toGL_red]; fin_cases i <;> fin_cases j <;> simp [cZ]

lemma expands (hBV : BourgainVarju) : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 1 ≤ q →
    CayExpands (tset (a (ZMod q)) (b (ZMod q)) (c (ZMod q))) ε := by
  obtain ⟨ε, hε, h⟩ := (hBV 3 (by norm_num) (wset wZ cZ) wset_symm dense).1
  refine ⟨ε, hε, fun q hq => ?_⟩
  have h1 := (h q hq).map (SpecialLinearGroup.toGL (n := Fin 3) (R := ZMod q))
    SpecialLinearGroup.toGL_injective
  convert h1 using 1
  rw [tset_wset, ← toGL_w, ← toGL_c, ← wset_map SpecialLinearGroup.toGL, ← wset_map (red 3 q)]
  congr!

/-! ### The group modulo `q` -/

lemma wset_le {G : Type*} [Group G] {w C : G} {K : Subgroup G} (hw : w ∈ K) (hC : C ∈ K) :
    Subgroup.closure (wset w C : Set G) ≤ K := by
  have hb : ∀ i, bl w C i ∈ K := by
    intro i
    fin_cases i
    · exact K.mul_mem hw (K.pow_mem hC _)
    · exact K.mul_mem (K.mul_mem (K.mul_mem hw hC) hw) (K.pow_mem hC _)
    · exact K.mul_mem (K.mul_mem (K.mul_mem hw (K.pow_mem hC _)) hw) (K.pow_mem hC _)
    · exact K.mul_mem (K.mul_mem (K.mul_mem hw (K.pow_mem hC _)) hw) hC
  refine (Subgroup.closure_le _).2 fun x hx => ?_
  obtain ⟨⟨j, s⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have := K.mul_mem (K.inv_mem (hb 0)) (hb j.succ)
  cases s
  · simpa using K.inv_mem this
  · simpa using this

lemma det_A (R : Type*) [CommRing R] : (A R).det = -1 := by simp [A, det_fin_three]
lemma det_B (R : Type*) [CommRing R] : (B R).det = -1 := by simp [B, det_fin_three]
lemma det_C (R : Type*) [CommRing R] : (C R).det = -1 := by simp [C, det_fin_three]

/-- The group is that of all matrices of determinant `±1`. -/
lemma group_eq (h : (Subgroup.closure (wset wZ cZ : Set (SpecialLinearGroup (Fin 3) ℤ))).map
    (red 3 q) = ⊤) (g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) :
    g ∈ Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q)} :
      Set (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) ↔ g.1.det = 1 ∨ g.1.det = -1 := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (det_A _)
      · exact Or.inr (det_B _)
      · exact Or.inr (det_C _)
    | one => simp
    | mul x y _ _ hx hy =>
      rw [Units.val_mul, det_mul]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
    | inv x _ hx =>
      have : x.1.det * (x⁻¹).1.det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
      rcases hx with hx | hx <;> rw [hx] at this
      · left; simpa using this
      · right; linear_combination -this
  · have hSL : ∀ g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ, g.1.det = 1 →
        g ∈ Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q)} :
          Set (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) := by
      intro g hg
      have h1 : (⟨g.1, hg⟩ : SpecialLinearGroup (Fin 3) (ZMod q)) ∈
          (Subgroup.closure (wset wZ cZ : Set (SpecialLinearGroup (Fin 3) ℤ))).map (red 3 q) := by
        rw [h]; trivial
      obtain ⟨y, hy, e⟩ := h1
      have h2 : Subgroup.closure (wset wZ cZ : Set (SpecialLinearGroup (Fin 3) ℤ)) ≤
          (Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q)} :
            Set (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ)).comap
              (SpecialLinearGroup.toGL.comp (red 3 q)) := by
        refine wset_le ?_ ?_ <;> rw [Subgroup.mem_comap, MonoidHom.comp_apply]
        · rw [toGL_w]; exact Subgroup.mul_mem _ ma mb
        · rw [toGL_c]; exact Subgroup.mul_mem _ ma mc
      have h3 := h2 hy
      rw [Subgroup.mem_comap, MonoidHom.comp_apply, e] at h3
      convert h3 using 1
      exact Units.ext rfl
    rintro (hg | hg)
    · exact hSL g hg
    · have h1 : a (ZMod q) * (a (ZMod q) * g) = g := by
        rw [← mul_assoc, show a (ZMod q) * a (ZMod q) = 1 from Units.ext (AA _), one_mul]
      rw [← h1]
      refine Subgroup.mul_mem _ ma (hSL _ ?_)
      rw [Units.val_mul, det_mul, hg, show (a (ZMod q)).1.det = -1 from det_A _]; ring

lemma order_bc (hq : q.Coprime 2) : orderOf (b (ZMod q) * c (ZMod q)) = q := by
  apply Nat.dvd_antisymm
  · refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
    rw [bc_pow, ZMod.natCast_self, U_zero]; rfl
  · have h := bc_pow (R := ZMod q) (orderOf (b (ZMod q) * c (ZMod q)))
    rw [pow_orderOf_eq_one] at h
    have h1 := congrFun (congrFun h 2) 1
    have h2 : ((2 * orderOf (b (ZMod q) * c (ZMod q)) : ℕ) : ZMod q) = 0 := by
      push_cast; simpa [U] using h1.symm
    exact hq.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff _ _).1 h2)

lemma order_ac : orderOf (a (ZMod q) * c (ZMod q)) = q := by
  apply Nat.dvd_antisymm
  · refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
    rw [ac_pow, ZMod.natCast_self, T_zero]; rfl
  · have h := ac_pow (R := ZMod q) (orderOf (a (ZMod q) * c (ZMod q)))
    rw [pow_orderOf_eq_one] at h
    have h1 := congrFun (congrFun h 0) 2
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    simpa [T] using h1.symm

/-- the elements of `D = ⟨b, c⟩` -/
lemma mem_D {g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ}
    (hg : g ∈ Subgroup.closure {b (ZMod q), c (ZMod q)}) :
    ∃ k : ZMod q, g.1 = U k ∨ g.1 = U k * B (ZMod q) := by
  have key : ∀ x y : ZMod q, U x * B (ZMod q) * U y = U (x - y) * B (ZMod q) := fun x y => by
    rw [mul_assoc, U_B, ← mul_assoc, U_mul, sub_eq_add_neg]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Or.inr (by rw [U_zero, one_mul]; rfl)⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [← U_B, ← U_one, ← mul_assoc, BB, one_mul]; rfl
  | one => exact ⟨0, Or.inl (by rw [U_zero]; rfl)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    rw [Units.val_mul]
    rcases hk with hk | hk <;> rcases hl with hl | hl <;> rw [hk, hl]
    · exact ⟨_, Or.inl (U_mul _ _)⟩
    · exact ⟨k + l, Or.inr (by rw [← mul_assoc, U_mul])⟩
    · exact ⟨_, Or.inr (key _ _)⟩
    · exact ⟨k - l, Or.inl (by rw [← mul_assoc, key, mul_assoc, BB, mul_one])⟩
  | inv x _ hx =>
    obtain ⟨k, hk⟩ := hx
    have hi : ∀ y : Matrix (Fin 3) (Fin 3) (ZMod q), x.1 * y = 1 → (x⁻¹).1 = y := fun y hy => by
      rw [← mul_one (x⁻¹).1, ← hy, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mul]
    rcases hk with hk | hk
    · exact ⟨-k, Or.inl (hi _ (by rw [hk, U_mul, add_neg_cancel, U_zero]))⟩
    · exact ⟨k, Or.inr (hi _ (by
        rw [hk, ← mul_assoc, key, sub_self, U_zero, one_mul, BB]))⟩

/-- `D` fixes the first row vector. -/
lemma fix {g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ}
    (hg : g ∈ Subgroup.closure {b (ZMod q), c (ZMod q)}) : g.1 0 0 = 1 ∧ g.1 0 1 = 0 ∧ g.1 0 2 = 0 := by
  obtain ⟨k, h | h⟩ := mem_D hg <;> rw [h]
  · simp [U]
  · have : U k * B (ZMod q) = !![1, 0, 0; k * (5 * k + 4) + (2 * k + 1), -(2 * k + 1), 2 * k + 2;
        k * (5 * k - 1) + 2 * k, -(2 * k), 2 * k + 1] := by unfold U B; mat3
    rw [this]; simp

/-- `D ∩ aDa` has at most two elements. (The text shows that it is trivial; this is enough.) -/
lemma meet (hq : q.Coprime 2) : Nat.card (Subgroup.closure {b (ZMod q), c (ZMod q)} ⊓
    (Subgroup.closure {b (ZMod q), c (ZMod q)}).map (MulAut.conj (a (ZMod q))).toMonoidHom :
      Subgroup (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) ≤ 2 := by
  have h2 : IsUnit (2 : ZMod q) := by
    have := (ZMod.isUnit_iff_coprime 2 q).2 hq.symm
    exact_mod_cast this
  obtain ⟨r, hr⟩ := h2.exists_right_inv
  let g₀ : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ :=
    if h : ∃ g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ, g.1 = A _ * (U (-r) * B _) * A _
      then h.choose else 1
  have hsub : ((Subgroup.closure {b (ZMod q), c (ZMod q)} ⊓
      (Subgroup.closure {b (ZMod q), c (ZMod q)}).map (MulAut.conj (a (ZMod q))).toMonoidHom :
      Subgroup (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) : Set _) ⊆ {1, g₀} := by
    rintro g ⟨h1, y, hy, rfl⟩
    have ha : (a (ZMod q))⁻¹ = a (ZMod q) := rfl
    have e3 : ((MulAut.conj (a (ZMod q))).toMonoidHom y).1 = A _ * y.1 * A _ := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ha, Units.val_mul]; rfl
    have f := fix h1
    rw [e3] at f
    obtain ⟨k, hk | hk⟩ := mem_D hy
    · left
      have e : A (ZMod q) * U k * A _ = !![2 - 10*k^2 - 3*k - 1, 10*k^2 + 7*k, 10*k^2 - k;
          -(k * (5 * k + 4)), k * (5 * k + 4) + 2 * k + 1, k * (5 * k + 4) - 2 * k;
          -(k * (5 * k - 1)), k * (5 * k - 1) + 2 * k, k * (5 * k - 1) + 1 - 2 * k] := by
        unfold A U; mat3
      rw [hk, e] at f
      have f1 : 10*k^2 + 7*k = 0 := by simpa using f.2.1
      have f2 : 10*k^2 - k = 0 := by simpa using f.2.2
      have hk0 : k = 0 := by linear_combination r * r * r * (f1 - f2) - (4 * r * r * k + 2 * r * k + k) * hr
      apply Units.ext
      rw [e3, hk, hk0, U_zero, mul_one, AA]; rfl
    · right
      have e : A (ZMod q) * (U k * B _) * A _ = !![1 - 10*k^2 - 7*k - 1, 10*k^2 + 3*k - 1,
          10*k^2 + 11*k + 3;
          -(5*k^2 + 6*k + 1), 5*k^2 + 4*k, 5*k^2 + 8*k + 3;
          -(5*k^2 + k), 5*k^2 - k, 5*k^2 + 3*k + 1] := by unfold A U B; mat3
      rw [hk, e] at f
      have f1 : 10*k^2 + 3*k - 1 = 0 := by simpa using f.2.1
      have f2 : 10*k^2 + 11*k + 3 = 0 := by simpa using f.2.2
      have hk0 : k = -r := by
        linear_combination r * r * r * (f2 - f1) - (4 * r * r * k + 2 * r * k + k + 2 * r * r + r) * hr
      have hex : ∃ g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ, g.1 = A _ * (U (-r) * B _) * A _ :=
        ⟨_, by rw [e3, hk, hk0]⟩
      rw [Set.mem_singleton_iff]
      apply Units.ext
      simp only [g₀, dite_eq_left hex]
      rw [hex.choose_spec, e3, hk, hk0]
  calc _ = (_ : Set (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ).ncard := Nat.card_coe_set_eq _
    _ ≤ ({1, g₀} : Set _).ncard := Set.ncard_le_ncard hsub
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-! ### Good words -/

/-- the rows a good word can reach after a letter `c` -/
def StA (x y z : ℤ) : Prop := 0 < x ∧ 0 ≤ y ∧ z ≤ 0 ∧ 0 ≤ x + 2 * z
/-- and after a letter `b` -/
def StB (x y z : ℤ) : Prop := 0 ≤ x ∧ x + y < 0 ∧ x + 3 * y + z ≤ 0 ∧ 0 ≤ x + 5 * y + 2 * z

/-- the first row of `g` is `(x, y, z)` modulo `q` -/
def Row (g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) (x y z : ℤ) : Prop :=
  g.1 0 0 = x ∧ g.1 0 1 = y ∧ g.1 0 2 = z

lemma row_b {g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ} {x y z : ℤ} (h : Row g x y z) :
    Row (g * a (ZMod q) * b (ZMod q)) y (-(x + y)) (3 * x + 2 * y + z) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : (g * a (ZMod q) * b (ZMod q)).1 = g.1 * (A _ * B _) := by
    rw [Units.val_mul, Units.val_mul, mul_assoc]; rfl
  have e' : A (ZMod q) * B (ZMod q) = !![0, -1, 3; 1, -1, 2; 0, 0, 1] := by unfold A B; mat3
  unfold Row
  rw [e, e']
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3] <;> ring

lemma row_c {g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ} {x y z : ℤ} (h : Row g x y z) :
    Row (g * a (ZMod q) * c (ZMod q)) (3 * x + 4 * z) (3 * x + y + 2 * z) (-(x + z)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : (g * a (ZMod q) * c (ZMod q)).1 = g.1 * (A _ * C _) := by
    rw [Units.val_mul, Units.val_mul, mul_assoc]; rfl
  have e' : A (ZMod q) * C (ZMod q) = !![3, 3, -1; 0, 1, 0; 4, 2, -1] := by unfold A C; mat3
  unfold Row
  rw [e, e']
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3] <;> ring

lemma run (hbc : b (ZMod q) ≠ c (ZMod q)) (x : ℕ → (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) (n : ℕ)
    (hx : GoodWord (b (ZMod q)) (c (ZMod q)) x n) :
    ∃ u v t : ℤ, |u| ≤ 10 ^ n ∧ |v| ≤ 10 ^ n ∧ |t| ≤ 10 ^ n ∧ (0 < n → v ≠ 0) ∧
      (StA u v t ∨ StB u v t ∧ 0 < n ∧ x (n - 1) = b (ZMod q)) ∧ Row (walk (a (ZMod q)) x n) u v t := by
  induction n with
  | zero =>
    exact ⟨1, 0, 0, by simp, by simp, by simp, by simp, Or.inl (by unfold StA; omega),
      by simp [Row, walk]⟩
  | succ n ih =>
    obtain ⟨u, v, t, h1, h2, h3, -, h5, h6⟩ :=
      ih ⟨fun i hi => hx.1 i (by omega), fun i hi => hx.2.1 i (by omega), fun i hi => hx.2.2 i (by omega)⟩
    have hp : (10 : ℤ) ^ (n + 1) = 10 * 10 ^ n := by ring
    rw [abs_le] at h1 h2 h3
    rw [hp]
    simp only [abs_le]
    generalize (10 : ℤ) ^ n = N at *
    rcases hx.1 n (by omega) with h | h
    · have hA : StA u v t := by
        rcases h5 with h5 | ⟨-, h0, h5⟩
        · exact h5
        · have := hx.2.1 (n - 1) (by omega) h5
          rw [Nat.sub_add_cancel h0] at this
          exact absurd (h.symm.trans this) hbc
      unfold StA StB at *
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, Or.inr ⟨?_, by omega, by simpa using h⟩,
        by simp only [walk, h]; exact row_b h6⟩ <;> omega
    · unfold StA StB at *
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, Or.inl ?_, by simp only [walk, h]; exact row_c h6⟩ <;> omega

/-- A good word of length `n` with `10ⁿ < q` is not in `D`. -/
lemma not_mem (hbc : b (ZMod q) ≠ c (ZMod q)) (x : ℕ → (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) (n : ℕ)
    (h1 : 1 ≤ n) (hn : 10 ^ n < q) (hx : GoodWord (b (ZMod q)) (c (ZMod q)) x n) :
    walk (a (ZMod q)) x n ∉ Subgroup.closure {b (ZMod q), c (ZMod q)} := by
  intro hm
  obtain ⟨u, v, t, -, h2, -, h4, -, h6⟩ := run hbc x n hx
  have h7 : (v : ZMod q) = 0 := h6.2.1.symm.trans (fix hm).2.1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h7
  have h8 := Int.le_of_dvd (abs_pos.2 (h4 h1)) ((dvd_abs _ _).2 h7)
  have h10 : (10 : ℤ) ^ n < q := by exact_mod_cast hn
  linarith

lemma entry {x y : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ} (h : x = y) (i j : Fin 3) :
    x.1 i j = y.1 i j := by rw [h]

/-- **Theorem W3** of `WIDER.md`. There is `q₀` such that for every `q > q₀` prime to `q₀` the
matrices `a`, `b`, `c` generate the group of all matrices of determinant `±1` modulo `q`, all three
have determinant `-1` (so the graph is bipartite), `bc` and `ac` have order `q`, and the Cayley graph
has a Hamilton cycle. Assumed: the theorem of Bourgain and Varjú. -/
theorem hamilton (hBV : BourgainVarju) : ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, q₀ < q → q.Coprime q₀ →
    (∀ g : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ,
      g ∈ Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q)} : Set _) ↔
        g.1.det = 1 ∨ g.1.det = -1) ∧
    ((a (ZMod q)).1.det = -1 ∧ (b (ZMod q)).1.det = -1 ∧ (c (ZMod q)).1.det = -1) ∧
    (orderOf (a (ZMod q) * b (ZMod q)) = 3 ∧ orderOf (b (ZMod q) * c (ZMod q)) = q ∧
      orderOf (a (ZMod q) * c (ZMod q)) = q) ∧
    HamCay (a (ZMod q)) (b (ZMod q)) (c (ZMod q)) := by
  obtain ⟨ε, hε, hexp⟩ := expands hBV
  obtain ⟨q₁, hq₁, hgen⟩ := (hBV 3 (by norm_num) (wset wZ cZ) wset_symm dense).2
  have hls : 0 < Real.log 10 := Real.log_pos (by norm_num)
  obtain ⟨K, hK, h⟩ := fast_mixing_ambient.{0} hε (c₀ := 1 / (18 * Real.log 10)) (by positivity)
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ 1 / (9 * K) * x := by
    have := (Real.isLittleO_log_id_atTop).bound (c := 1 / (9 * K)) (by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with x hx h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
    exact hx
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hlog
  refine ⟨2 * q₁ * (3 + ⌈X⌉₊ + ⌈Real.exp K⌉₊), Nat.mul_pos (by omega) (by omega), fun q hq hco => ?_⟩
  have hc2 : q.Coprime 2 := (hco.coprime_dvd_right (Dvd.intro _ (mul_assoc 2 q₁ _).symm))
  have hc1 : q.Coprime q₁ :=
    hco.coprime_dvd_right (Dvd.intro_left 2 rfl |>.trans (Dvd.intro _ rfl))
  have hq' : 3 + ⌈X⌉₊ + ⌈Real.exp K⌉₊ < q := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hq
  have hq2 : X ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈X⌉₊ ≤ q))
  have hq3 : Real.exp K ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp K⌉₊ ≤ q))
  have : NeZero q := ⟨by omega⟩
  have : Fact (2 < q) := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hneg : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have h10 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨by omega⟩
    exact one_ne_zero
  have hbc : b (ZMod q) ≠ c (ZMod q) := fun h => hneg (entry h 1 1)
  have hab : a (ZMod q) ≠ b (ZMod q) := fun h => hneg (entry h 0 0)
  have hab3 : (a (ZMod q) * b (ZMod q)) ^ 3 = 1 := by
    rw [← toGL_w, ← map_pow, ← map_pow, wZ3, map_one, map_one]
  have hbc' := order_bc hc2
  refine ⟨group_eq (hgen q (by omega) hc1), ⟨det_A _, det_B _, det_C _⟩, ⟨?_, hbc', order_ac⟩, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime hab3 fun h => hab ?_
    rw [mul_eq_one_iff_eq_inv] at h; exact h
  have sq : ∀ x : (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ, x⁻¹ = x → x ^ 2 = 1 := fun x hx => by
    rw [pow_two]; nth_rewrite 1 [← hx]; exact inv_mul_cancel x
  set H := Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q)} :
    Set (Matrix (Fin 3) (Fin 3) (ZMod q))ˣ) with hH
  have hHq : Nat.card H ≤ q ^ 9 := by
    calc Nat.card H ≤ Nat.card (Matrix (Fin 3) (Fin 3) (ZMod q)) :=
          Nat.card_le_card_of_injective (fun x => x.1.1) fun x y h => Subtype.ext (Units.ext h)
      _ = q ^ 9 := by
        rw [Matrix, Nat.card_fun, Nat.card_fun]; simp [← pow_mul]
  have hHm : q ≤ Nat.card H := by
    refine hbc'.symm.le.trans ?_
    rw [← Nat.card_zpowers]
    refine Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le ?_)
    rw [Subgroup.zpowers_le]; exact Subgroup.mul_mem _ mb mc
  have hH0 : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hL : Real.log (Nat.card H) ≤ 9 * Real.log q := by
    have : (9 : ℝ) * Real.log q = Real.log ((q : ℝ) ^ 9) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log hH0 (by exact_mod_cast hHq)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  refine h _ (a (ZMod q)) (b (ZMod q)) (c (ZMod q)) (sq _ rfl) (sq _ rfl) (sq _ rfl)
    (fun h => hneg (entry h 0 0)) (fun h => hneg (entry h 1 1)) (fun h => hneg (entry h 2 2))
    hab (fun h => hneg (entry h 0 0)) hbc hab3 ?_ (hexp q (by omega)) ?_ ?_
  · rw [Real.le_log_iff_exp_le hH0]
    exact hq3.trans (by exact_mod_cast hHm)
  · intro x n h1 h2 hx
    refine not_mem hbc x n h1 ?_ hx
    have h3 : (n : ℝ) * Real.log 10 < Real.log q := by
      have h4 : (n : ℝ) ≤ 1 / (18 * Real.log 10) * (9 * Real.log q) :=
        h2.trans (mul_le_mul_of_nonneg_left hL (by positivity))
      have h5 : 1 / (18 * Real.log 10) * (9 * Real.log q) * Real.log 10 = Real.log q / 2 := by
        field_simp; norm_num
      have := mul_le_mul_of_nonneg_right h4 hls.le
      linarith
    rw [← Real.log_pow, Real.log_lt_log_iff (by positivity) hq0] at h3
    exact_mod_cast h3
  · rw [hbc']
    have h1 := hX q hq2
    have h2 : (0 : ℝ) < K := by linarith
    have h3 := meet (q := q) hc2
    have h4 : (0 : ℝ) ≤ Real.log (Nat.card H) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
    calc _ ≤ K * Real.log (Nat.card H) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast h3
      _ ≤ K * (9 * (1 / (9 * K) * q)) * 2 := by gcongr; linarith
      _ = 2 * q := by field_simp

end HardCase.W3

#print axioms HardCase.W3.hamilton
