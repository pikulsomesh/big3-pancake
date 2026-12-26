import HardCase.Ambient

/-! Theorem W2 of `lovasz/WIDER.md`: a family of 2 × 2 matrices modulo every large `q`. -/

namespace HardCase.W2

open HardCase Matrix
open Classical

section Mat
variable (R : Type) [CommRing R]

/-- `a = [[0, 1], [1, 0]]` -/
def a : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
/-- `b = [[1, -1], [0, -1]]` -/
def b : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![1, -1; 0, -1], !![1, -1; 0, -1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
/-- `c = [[1, s], [0, -1]]` -/
def c (s : ℕ) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![1, (s : R); 0, -1], !![1, (s : R); 0, -1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
end Mat

/-! ### Good words over the integers -/

/-- the vectors a good word can reach after a letter `c`, up to sign -/
def StA (x y : ℤ) : Prop := (x ≤ 0 ∧ -x ≤ y ∧ 0 < y) ∨ (0 ≤ x ∧ x ≤ -y ∧ y < 0)
/-- and after a letter `b` -/
def StB (x y : ℤ) : Prop := (0 < x ∧ x ≤ y) ∨ (x < 0 ∧ y ≤ x)

variable {q s : ℕ}

/-- `v` modulo `q` -/
def vec (q : ℕ) (x y : ℤ) : Fin 2 → ZMod q := ![(x : ZMod q), (y : ZMod q)]

lemma ac_vec (x y : ℤ) : (a (ZMod q) * c (ZMod q) s).1.mulVec (vec q x y) = vec q (-y) (x + s * y) := by
  ext i; fin_cases i <;> simp [a, c, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma ab_vec (x y : ℤ) : (a (ZMod q) * b (ZMod q)).1.mulVec (vec q x y) = vec q (-y) (x - y) := by
  ext i; fin_cases i <;> simp [a, b, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma run (hs : 2 ≤ s) (hbc : b (ZMod q) ≠ c (ZMod q) s) (x : ℕ → (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ)
    (n : ℕ) (hx : GoodWord (b (ZMod q)) (c (ZMod q) s) x n) (u v : ℤ) (N : ℕ) (hu : |u| ≤ N)
    (hv : |v| ≤ N) (hst : StA u v ∨ (StB u v ∧ (0 < n → x (n - 1) = c (ZMod q) s))) :
    ∃ u' v' : ℤ, |v'| ≤ N * (s + 1) ^ n ∧ v' ≠ 0 ∧
      (walk (a (ZMod q)) x n).1.mulVec (vec q u v) = vec q u' v' := by
  induction n generalizing u v N with
  | zero =>
    refine ⟨u, v, by simpa using hv, ?_, by simp [walk]⟩
    rcases hst with (h | h) | ⟨h | h, -⟩ <;> omega
  | succ n ih =>
    have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
    have hx' : GoodWord (b (ZMod q)) (c (ZMod q) s) x n :=
      ⟨fun i hi => hx.1 i (by omega), fun i hi => hx.2.1 i (by omega), fun i hi => hx.2.2 i (by omega)⟩
    have hN : (N : ℤ) * (s + 1) ^ (n + 1) = ((N * (s + 1) : ℕ) : ℤ) * (s + 1) ^ n := by
      push_cast; ring
    have e : ∀ w, (walk (a (ZMod q)) x (n + 1)).1.mulVec w =
        (walk (a (ZMod q)) x n).1.mulVec ((a (ZMod q) * x n).1.mulVec w) := fun w => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← mul_assoc]; rfl
    rw [abs_le] at hu hv
    rw [hN]
    rcases hx.1 n (by omega) with h | h
    · -- the letter `b`; the state is `A`
      have hA : StA u v := by
        rcases hst with h1 | ⟨-, h1⟩
        · exact h1
        · have := h1 (by omega)
          rw [Nat.add_sub_cancel] at this
          exact absurd (h.symm.trans this) hbc
      obtain ⟨u', v', h1, h2, h3⟩ := ih hx' (-v) (u - v) (N * (s + 1))
        (by push_cast; rw [abs_le]; constructor <;> nlinarith)
        (by push_cast; rw [abs_le]; constructor <;> nlinarith)
        (Or.inr ⟨by unfold StA StB at *; omega, fun hn => by
          have hn' := hx.2.1 (n - 1) (by omega)
          rw [Nat.sub_add_cancel hn] at hn'
          rcases hx.1 (n - 1) (by omega) with h4 | h4
          · exact absurd (h.symm.trans (hn' h4)) hbc
          · exact h4⟩)
      exact ⟨u', v', h1, h2, by rw [e, h, ab_vec, h3]⟩
    · have h0 : StA (-v) (u + s * v) := by
        unfold StA StB at *
        rcases hst with (h1 | h1) | ⟨h1 | h1, -⟩
        · left; refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
        · right; refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
        · left; refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
        · right; refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
      obtain ⟨u', v', h1, h2, h3⟩ := ih hx' (-v) (u + s * v) (N * (s + 1))
        (by push_cast; rw [abs_le]; constructor <;> nlinarith)
        (by push_cast; rw [abs_le]; constructor <;> nlinarith) (Or.inl h0)
      exact ⟨u', v', h1, h2, by rw [e, h, ac_vec, h3]⟩

/-- `D` fixes the first basis vector. -/
lemma fix {g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ}
    (hg : g ∈ Subgroup.closure {b (ZMod q), c (ZMod q) s}) : g.1.mulVec (vec q 1 0) = vec q 1 0 := by
  let S : Subgroup (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ :=
    { carrier := {g | g.1.mulVec (vec q 1 0) = vec q 1 0}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        change (x.1 * y.1).mulVec _ = _
        rw [← Matrix.mulVec_mulVec, show y.1.mulVec _ = _ from hy]; exact hx
      inv_mem' := fun {x} hx => by
        change (x⁻¹).1.mulVec _ = _
        conv_lhs => rw [← show x.1.mulVec (vec q 1 0) = vec q 1 0 from hx]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] }
  have : Subgroup.closure {b (ZMod q), c (ZMod q) s} ≤ S := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (rfl | rfl)
    · change (b (ZMod q)).1.mulVec _ = _
      ext i; fin_cases i <;> simp [b, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change (c (ZMod q) s).1.mulVec _ = _
      ext i; fin_cases i <;> simp [c, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact this hg

/-- A good word of length `n` with `(s + 1)ⁿ < q` is not in `D`. -/
lemma not_mem (hs : 2 ≤ s) (hbc : b (ZMod q) ≠ c (ZMod q) s)
    (x : ℕ → (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ) (n : ℕ) (h1 : 1 ≤ n) (hn : (s + 1) ^ n < q)
    (hx : GoodWord (b (ZMod q)) (c (ZMod q) s) x n) :
    walk (a (ZMod q)) x n ∉ Subgroup.closure {b (ZMod q), c (ZMod q) s} := by
  intro hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have h2 := fix hm
  have h3 : (a (ZMod q) * x n).1.mulVec (vec q 1 0) = vec q 0 1 := by
    rcases hx.1 n (by omega) with h | h <;> rw [h]
    · rw [ab_vec]; simp
    · rw [ac_vec]; simp
  have e : (walk (a (ZMod q)) x (n + 1)).1.mulVec (vec q 1 0) =
      (walk (a (ZMod q)) x n).1.mulVec (vec q 0 1) := by
    rw [← h3, Matrix.mulVec_mulVec, ← Units.val_mul, ← mul_assoc]; rfl
  obtain ⟨u, v, h4, h5, h6⟩ := run hs hbc x n
    ⟨fun i hi => hx.1 i (by omega), fun i hi => hx.2.1 i (by omega), fun i hi => hx.2.2 i (by omega)⟩ 0 1 1 (by simp) (by simp)
    (Or.inl (Or.inl (by norm_num)))
  rw [e, h6] at h2
  have h7 : (v : ZMod q) = 0 := by simpa [vec] using congrFun h2 1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h7
  have h8 := Int.le_of_dvd (abs_pos.2 h5) ((dvd_abs _ _).2 h7)
  have h9 : ((s : ℤ) + 1) ^ n ≤ (s + 1) ^ (n + 1) := by
    rw [pow_succ]
    have : (0 : ℤ) < (s + 1) ^ n := by positivity
    nlinarith
  have h10 : ((s : ℤ) + 1) ^ (n + 1) < q := by exact_mod_cast hn
  push_cast at h4
  linarith

/-! ### Expansion -/

/-- `ab` as an element of `SL₂(ℤ)` -/
def wZ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, -1], by simp [det_fin_two]⟩
/-- `ac` as an element of `SL₂(ℤ)` -/
def cZ (s : ℕ) : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, (s : ℤ)], by simp [det_fin_two]⟩

lemma wZ3 : wZ ^ 3 = 1 := by decide

lemma dense (s : ℕ) : ZariskiDense (Subgroup.closure (wset wZ (cZ s) :
    Set (SpecialLinearGroup (Fin 2) ℤ))) := by
  obtain ⟨h1, h2, -⟩ := wset_core (w := wZ) (C := cZ s) wZ3
  refine dense_two (n := s + 1) (by positivity) h1 h2 ?_ ?_
  · rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wZ, cZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wZ, cZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma toGL_w : SpecialLinearGroup.toGL (red 2 q wZ) = a (ZMod q) * b (ZMod q) := by
  apply Units.ext
  ext i j; rw [toGL_red]; fin_cases i <;> fin_cases j <;>
    simp [wZ, a, b, Matrix.mul_apply, Fin.sum_univ_two]
lemma toGL_c : SpecialLinearGroup.toGL (red 2 q (cZ s)) = a (ZMod q) * c (ZMod q) s := by
  apply Units.ext
  ext i j; rw [toGL_red]; fin_cases i <;> fin_cases j <;>
    simp [cZ, a, c, Matrix.mul_apply, Fin.sum_univ_two]

lemma expands (hBV : BourgainVarju) (s : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 1 ≤ q →
    CayExpands (tset (a (ZMod q)) (b (ZMod q)) (c (ZMod q) s)) ε := by
  obtain ⟨ε, hε, h⟩ := (hBV 2 le_rfl (wset wZ (cZ s)) wset_symm (dense s)).1
  refine ⟨ε, hε, fun q hq => ?_⟩
  have h1 := (h q hq).map (SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod q))
    SpecialLinearGroup.toGL_injective
  convert h1 using 1
  rw [tset_wset, ← toGL_w, ← toGL_c, ← wset_map SpecialLinearGroup.toGL, ← wset_map (red 2 q)]
  congr!

/-! ### The group modulo `q` -/

lemma bc_pow (k : ℕ) : ((b (ZMod q) * c (ZMod q) s) ^ k).1 = !![1, (k : ZMod q) * (s + 1); 0, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, c, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma order_bc [NeZero q] : q ≤ orderOf (b (ZMod q) * c (ZMod q) s) * (s + 1) := by
  have h := bc_pow (q := q) (s := s) (orderOf (b (ZMod q) * c (ZMod q) s))
  rw [pow_orderOf_eq_one] at h
  have h1 := congrFun (congrFun h 0) 1
  simp only [Units.val_one, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false] at h1
  have h2 : ((orderOf (b (ZMod q) * c (ZMod q) s) * (s + 1) : ℕ) : ZMod q) = 0 := by
    push_cast; exact h1.symm
  exact Nat.le_of_dvd (Nat.mul_pos (orderOf_pos _) (by omega))
    ((ZMod.natCast_eq_zero_iff _ _).1 h2)

/-- `D ∩ aDa = 1` -/
lemma meet : Subgroup.closure {b (ZMod q), c (ZMod q) s} ⊓
    (Subgroup.closure {b (ZMod q), c (ZMod q) s}).map (MulAut.conj (a (ZMod q))).toMonoidHom = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨h1, y, h2, rfl⟩
  have e1 := fix h1
  have e2 := fix h2
  rw [Subgroup.mem_bot]
  have ha : (a (ZMod q))⁻¹ = a (ZMod q) := rfl
  have e3 : ((MulAut.conj (a (ZMod q))).toMonoidHom y).1 = (a (ZMod q)).1 * y.1 * (a (ZMod q)).1 := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ha, Units.val_mul]
  apply Units.ext
  rw [e3] at e1 ⊢
  have f1 := congrFun e1 0
  have f2 := congrFun e1 1
  have f3 := congrFun e2 0
  have f4 := congrFun e2 1
  simp only [a, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
    mul_one, mul_zero, add_zero, zero_mul, zero_add, one_mul] at f1 f2 f3 f4
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [a, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, f1, f2, f3, f4]

lemma entry {x y : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ} (h : x = y) (i j : Fin 2) :
    x.1 i j = y.1 i j := by rw [h]

/-- **Theorem W2** of `WIDER.md`. For `s ≥ 2` and all but finitely many `q`, the Cayley graph of the
group generated by `a = [[0, 1], [1, 0]]`, `b = [[1, -1], [0, -1]]`, `c = [[1, s], [0, -1]]` modulo
`q` has a Hamilton cycle. Assumed: the theorem of Bourgain and Varjú. -/
theorem hamilton (hBV : BourgainVarju) (s : ℕ) (hs : 2 ≤ s) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → HamCay (a (ZMod q)) (b (ZMod q)) (c (ZMod q) s) := by
  obtain ⟨ε, hε, hexp⟩ := expands hBV s
  have hls : 0 < Real.log (s + 1) := Real.log_pos (by have : (2 : ℝ) ≤ s := by exact_mod_cast hs
                                                      linarith)
  obtain ⟨C, hC, h⟩ := fast_mixing_ambient.{0} hε (c₀ := 1 / (8 * Real.log (s + 1))) (by positivity)
  -- `q` is large
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ 1 / (2 * C * (s + 1)) * x := by
    have := (Real.isLittleO_log_id_atTop).bound (c := 1 / (2 * C * (s + 1))) (by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with x hx h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
    exact hx
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hlog
  refine ⟨max (s + 3) (max ⌈X⌉₊ ⌈(s + 1) * Real.exp C⌉₊), fun q hq => ?_⟩
  have hq1 : s + 3 ≤ q := le_trans (le_max_left _ _) hq
  have hq2 : X ≤ q := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq)
  have hq3 : (s + 1) * Real.exp C ≤ q := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq)
  have : NeZero q := ⟨by omega⟩
  have : Fact (2 < q) := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hneg : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have hbc : b (ZMod q) ≠ c (ZMod q) s := by
    intro h
    have h1 : (-1 : ZMod q) = s := entry h 0 1
    have h2 : ((s + 1 : ℕ) : ZMod q) = 0 := by push_cast; rw [← h1]; ring
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h2)) (by omega)
  have h10 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨by omega⟩
    exact one_ne_zero
  have sq : ∀ x : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ, x⁻¹ = x → x ^ 2 = 1 := fun x hx => by
    rw [pow_two]; nth_rewrite 1 [← hx]; exact inv_mul_cancel x
  set H := Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q) s} :
    Set (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ) with hH
  have hm := order_bc (q := q) (s := s)
  have hm' : (q : ℝ) ≤ orderOf (b (ZMod q) * c (ZMod q) s) * (s + 1) := by exact_mod_cast hm
  have hHq : Nat.card H ≤ q ^ 4 := by
    calc Nat.card H ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod q)) :=
          Nat.card_le_card_of_injective (fun x => x.1.1) fun x y h => Subtype.ext (Units.ext h)
      _ = q ^ 4 := by
        rw [Matrix, Nat.card_fun, Nat.card_fun]; simp [← pow_mul]
  have hHm : orderOf (b (ZMod q) * c (ZMod q) s) ≤ Nat.card H := by
    rw [← Nat.card_zpowers]
    refine Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le ?_)
    rw [Subgroup.zpowers_le]; exact Subgroup.mul_mem _ mb mc
  have hH0 : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hL : Real.log (Nat.card H) ≤ 4 * Real.log q := by
    have : (4 : ℝ) * Real.log q = Real.log ((q : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log hH0 (by exact_mod_cast hHq)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  refine h _ (a (ZMod q)) (b (ZMod q)) (c (ZMod q) s) (sq _ rfl) (sq _ rfl) (sq _ rfl) ?_ ?_ ?_ ?_ ?_
    hbc ?_ ?_ (hexp q (by omega)) ?_ ?_
  · intro h
    exact h10.symm (entry h 0 0)
  · intro h
    exact hneg (entry h 1 1)
  · intro h
    exact hneg (entry h 1 1)
  · intro h
    exact h10.symm (entry h 0 0)
  · intro h
    exact h10.symm (entry h 0 0)
  · rw [← toGL_w, ← map_pow, ← map_pow, wZ3, map_one, map_one]
  · rw [Real.le_log_iff_exp_le hH0]
    have h1 : (orderOf (b (ZMod q) * c (ZMod q) s) : ℝ) ≤ Nat.card H := by exact_mod_cast hHm
    have h2 : (0 : ℝ) < s + 1 := by positivity
    nlinarith [hq3.trans hm']
  · intro x n h1 h2 hx
    refine not_mem hs hbc x n h1 ?_ hx
    have h3 : (n : ℝ) * Real.log (s + 1) < Real.log q := by
      have h4 : (n : ℝ) ≤ 1 / (8 * Real.log (s + 1)) * (4 * Real.log q) :=
        h2.trans (mul_le_mul_of_nonneg_left hL (by positivity))
      have h5 : 1 / (8 * Real.log ((s : ℝ) + 1)) * (4 * Real.log q) * Real.log (s + 1) =
          Real.log q / 2 := by field_simp; norm_num
      have := mul_le_mul_of_nonneg_right h4 hls.le
      linarith
    rw [← Real.log_pow, Real.log_lt_log_iff (by positivity) hq0] at h3
    exact_mod_cast h3
  · rw [meet, Subgroup.card_bot, Nat.cast_one, mul_one]
    have h1 := hX q hq2
    have h2 : (0 : ℝ) < C := by linarith
    calc C * Real.log (Nat.card H) ≤ C * (4 * (1 / (2 * C * (s + 1)) * q)) := by gcongr; linarith
      _ = 2 * (q / (s + 1)) := by field_simp; norm_num
      _ ≤ _ := by
        have : (q : ℝ) / (s + 1) ≤ orderOf (b (ZMod q) * c (ZMod q) s) := by
          rw [div_le_iff₀ (by positivity)]; exact hm'
        linarith

end HardCase.W2

#print axioms HardCase.W2.hamilton
