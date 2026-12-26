import HardCase.Modulus

/-! The remark in Theorem W2 of `lovasz/WIDER.md`: for `s = 2` and `q` prime to 6 the group is that of
all matrices of determinant `±1`, and `bc` and `ac` have order `q`. -/

namespace HardCase.W2

open Matrix

variable {q : ℕ}

/-- upper triangular -/
def up (t : ZMod q) : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
/-- lower triangular -/
def lo (t : ZMod q) : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

lemma up_mul (t : ZMod q) (g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ) : (up t * g).1 =
    !![g.1 0 0 + t * g.1 1 0, g.1 0 1 + t * g.1 1 1; g.1 1 0, g.1 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two]
lemma lo_mul (t : ZMod q) (g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ) : (lo t * g).1 =
    !![g.1 0 0, g.1 0 1; t * g.1 0 0 + g.1 1 0, t * g.1 0 1 + g.1 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo, Matrix.mul_apply, Fin.sum_univ_two]

variable {K : Subgroup (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ}

lemma mem_tri (hu : ∀ t, up t ∈ K) (hl : ∀ t, lo t ∈ K) (g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ)
    (hd : g.1.det = 1) (h0 : g.1 1 0 = 0) : g ∈ K := by
  rw [det_fin_two, h0, mul_zero, sub_zero] at hd
  have : g = up (g.1 0 0) * (lo (-g.1 1 1) * (up (g.1 0 0) * (up (-1) * (lo 1 * (up (-1) *
      up (g.1 1 1 * g.1 0 1)))))) := by
    apply Units.ext
    simp only [up_mul, lo_mul]
    simp only [up]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0] <;> grind
  rw [this]
  exact K.mul_mem (hu _) (K.mul_mem (hl _) (K.mul_mem (hu _) (K.mul_mem (hu _) (K.mul_mem (hl _)
    (K.mul_mem (hu _) (hu _))))))

/-- The elementary matrices generate all matrices of determinant 1 (Euclid's algorithm). -/
lemma mem_sl (hu : ∀ t, up t ∈ K) (hl : ∀ t, lo t ∈ K) (n : ℕ) : ∀ x y : ℕ, x + y ≤ n →
    ∀ g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ, g.1.det = 1 → g.1 0 0 = x → g.1 1 0 = y → g ∈ K := by
  have du : ∀ t (g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ), (up t * g).1.det = g.1.det := by
    intro t g; rw [Units.val_mul, det_mul]; simp [up, det_fin_two]
  have dl : ∀ t (g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ), (lo t * g).1.det = g.1.det := by
    intro t g; rw [Units.val_mul, det_mul]; simp [lo, det_fin_two]
  induction n with
  | zero =>
    intro x y hxy g hd _ h1
    exact mem_tri hu hl g hd (by rw [h1, (by omega : y = 0), Nat.cast_zero])
  | succ n ih =>
    intro x y hxy g hd h0 h1
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · exact mem_tri hu hl g hd (by rw [h1, Nat.cast_zero])
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have : lo (-1) * (up 1 * g) ∈ K := by
        refine mem_tri hu hl _ (by rw [dl, du, hd]) ?_
        rw [lo_mul, up_mul]; simp [h0]
      exact (K.mul_mem_cancel_left (hu 1)).1 ((K.mul_mem_cancel_left (hl _)).1 this)
    rcases le_total x y with h | h
    · refine (K.mul_mem_cancel_left (hl (-1))).1 (ih x (y - x) (by omega) _ (by rw [dl, hd]) ?_ ?_)
      · rw [lo_mul]; simpa using h0
      · rw [lo_mul]; simp [h0, h1, Nat.cast_sub h]; ring
    · refine (K.mul_mem_cancel_left (hu (-1))).1 (ih (x - y) y (by omega) _ (by rw [du, hd]) ?_ ?_)
      · rw [up_mul]; simp [h0, h1, Nat.cast_sub h]; ring
      · rw [up_mul]; simpa using h1

lemma ac_pow (k : ℕ) : ((a (ZMod q) * c (ZMod q) 2) ^ k).1 = !![1 - (k : ZMod q), -k; k, 1 + k] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, c, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- For `s = 2` and `q` prime to 6: the group is `{det = ±1}`, the three generators have determinant
`-1`, and `bc` and `ac` have order `q`. Nothing is assumed. -/
theorem remark (hq : q.Coprime 6) :
    (∀ g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ,
      g ∈ Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q) 2} : Set _) ↔
        g.1.det = 1 ∨ g.1.det = -1) ∧
    ((a (ZMod q)).1.det = -1 ∧ (b (ZMod q)).1.det = -1 ∧ (c (ZMod q) 2).1.det = -1) ∧
    orderOf (b (ZMod q) * c (ZMod q) 2) = q ∧ orderOf (a (ZMod q) * c (ZMod q) 2) = q := by
  have h3 : q.Coprime 3 := hq.coprime_dvd_right (by norm_num)
  have da : (a (ZMod q)).1.det = -1 := by simp [a, det_fin_two]
  have db : (b (ZMod q)).1.det = -1 := by simp [b, det_fin_two]
  have dc : (c (ZMod q) 2).1.det = -1 := by simp [c, det_fin_two]
  refine ⟨fun g => ⟨fun hg => ?_, ?_⟩, ⟨da, db, dc⟩, ?_, ?_⟩
  · induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact Or.inr da
      · exact Or.inr db
      · exact Or.inr dc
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
  · set K := Subgroup.closure ({a (ZMod q), b (ZMod q), c (ZMod q) 2} :
      Set (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ) with hK
    have hu : ∀ t, up t ∈ K := by
      intro t
      obtain ⟨r, hr⟩ := ((ZMod.isUnit_iff_coprime 3 q).2 h3.symm).exists_right_inv
      push_cast at hr
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ZMod q) = r * t := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simp at h3
        · have : NeZero q := ⟨by omega⟩
          exact ⟨(r * t).val, ZMod.natCast_zmod_val _⟩
      have : up t = (b (ZMod q) * c (ZMod q) 2) ^ n := by
        apply Units.ext
        rw [bc_pow, hn]
        have : r * t * ((2 : ℕ) + 1) = t := by push_cast; linear_combination t * hr
        rw [this]; rfl
      rw [this]
      exact K.pow_mem (K.mul_mem mb mc) _
    have hl : ∀ t, lo t ∈ K := by
      intro t
      have : lo t = a (ZMod q) * up t * a (ZMod q) := by
        apply Units.ext
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lo, up, a, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this]
      exact K.mul_mem (K.mul_mem ma (hu t)) ma
    have hq0 : NeZero q := ⟨by rintro rfl; simp at h3⟩
    have hs : ∀ g : (Matrix (Fin 2) (Fin 2) (ZMod q))ˣ, g.1.det = 1 → g ∈ K := fun g hg =>
      mem_sl hu hl _ _ _ le_rfl g hg (ZMod.natCast_zmod_val _).symm (ZMod.natCast_zmod_val _).symm
    rintro (hg | hg)
    · exact hs g hg
    · refine (K.mul_mem_cancel_left ma).1 (hs _ ?_)
      rw [Units.val_mul, det_mul, hg, da]; ring
  · apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
      rw [bc_pow, ZMod.natCast_self, zero_mul, Units.val_one, Matrix.one_fin_two]
    · have h := bc_pow (q := q) (s := 2) (orderOf (b (ZMod q) * c (ZMod q) 2))
      rw [pow_orderOf_eq_one] at h
      have h1 := congrFun (congrFun h 0) 1
      have h2 : ((orderOf (b (ZMod q) * c (ZMod q) 2) * 3 : ℕ) : ZMod q) = 0 := by
        have : (0 : ZMod q) = orderOf (b (ZMod q) * c (ZMod q) 2) * ((2 : ℕ) + 1) := by simpa using h1
        push_cast at this ⊢
        rw [this]; ring
      exact h3.dvd_of_dvd_mul_right ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  · apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
      rw [ac_pow, ZMod.natCast_self]; simp [Matrix.one_fin_two]
    · have h := ac_pow (q := q) (orderOf (a (ZMod q) * c (ZMod q) 2))
      rw [pow_orderOf_eq_one] at h
      have h1 := congrFun (congrFun h 1) 0
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      simpa using h1.symm

end HardCase.W2

#print axioms HardCase.W2.remark
