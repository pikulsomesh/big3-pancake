import Pgl2.Main

/-! The dense family of `lovasz/pgl2/PGL2.md`, section 5: the points are the ordered pairs of lines of `F²`,
and the hexagons are the positively oriented triples of lines. -/

namespace Pgl2

universe u v

open HardCase PathTheorem LargeOdd
open scoped MatrixGroups

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {F : Type v} [Field F] {G : Type u} [Group G]

/-- `f g` has the matrix `(p q; r t)`. -/
def Mt (f : G →* PGL(2, F)) (g : G) (p q r t : F) : Prop :=
  ∃ H : GL (Fin 2) F, (H : Mat F) = !![p, q; r, t] ∧ Matrix.ProjGenLinGroup.mk H = f g

section
variable {f : G →* PGL(2, F)}

lemma Mt.mul {g h : G} {p q r t p' q' r' t' : F} (h1 : Mt f g p q r t) (h2 : Mt f h p' q' r' t') :
    Mt f (g * h) (p * p' + q * r') (p * q' + q * t') (r * p' + t * r') (r * q' + t * t') := by
  obtain ⟨H, e1, e2⟩ := h1
  obtain ⟨K, e3, e4⟩ := h2
  refine ⟨H * K, ?_, by rw [map_mul, map_mul, e2, e4]⟩
  rw [Units.val_mul, e1, e3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

lemma Mt.det {g : G} {p q r t : F} (h : Mt f g p q r t) : p * t - q * r ≠ 0 := by
  obtain ⟨H, e, -⟩ := h
  have := (Matrix.isUnit_iff_isUnit_det (H : Mat F)).1 H.isUnit
  rw [e, Matrix.det_fin_two_of] at this
  exact this.ne_zero

lemma exists_Mt (f : G →* PGL(2, F)) (g : G) : ∃ p q r t, Mt f g p q r t := by
  obtain ⟨H, hH⟩ := Matrix.ProjGenLinGroup.mk_surjective (f g)
  exact ⟨H.1 0 0, H.1 0 1, H.1 1 0, H.1 1 1, H, by ext i j; fin_cases i <;> fin_cases j <;> rfl, hH⟩

lemma Mt.conv {g : G} {p q r t p' q' r' t' : F} (h1 : Mt f g p q r t) (h2 : Mt f g p' q' r' t') :
    ∃ k : F, k ≠ 0 ∧ p' = k * p ∧ q' = k * q ∧ r' = k * r ∧ t' = k * t := by
  obtain ⟨H, e1, e2⟩ := h1
  obtain ⟨K, e3, e4⟩ := h2
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 (e2.trans e4.symm)
  have h := congrArg (fun H : GL (Fin 2) F => (H : Mat F)) hu
  simp only [Units.val_mul, e1, e3, Matrix.GeneralLinearGroup.coe_scalar] at h
  have e := fun i j => congrFun (congrFun h i) j
  refine ⟨u, u.ne_zero, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, mul_comm] using (e 0 0).symm
  · simpa [Matrix.mul_apply, mul_comm] using (e 0 1).symm
  · simpa [Matrix.mul_apply, mul_comm] using (e 1 0).symm
  · simpa [Matrix.mul_apply, mul_comm] using (e 1 1).symm

lemma Mt.smul {g : G} {p q r t p' q' r' t' k : F} (h : Mt f g p q r t) (hk : k ≠ 0) (h1 : p' = k * p)
    (h2 : q' = k * q) (h3 : r' = k * r) (h4 : t' = k * t) : Mt f g p' q' r' t' := by
  obtain ⟨H, e1, e2⟩ := h
  refine ⟨H * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 k hk), ?_, by
    rw [map_mul, Matrix.ProjGenLinGroup.mk_scalar, mul_one, e2]⟩
  rw [Units.val_mul, e1, Matrix.GeneralLinearGroup.coe_scalar]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h1, h2, h3, h4, mul_comm]

lemma Mt.eq (hf : Function.Injective f) {g h : G} {p q r t : F} (h1 : Mt f g p q r t) (h2 : Mt f h p q r t) : g = h := by
  obtain ⟨H, e1, e2⟩ := h1
  obtain ⟨K, e3, e4⟩ := h2
  refine hf ?_
  rw [← e2, ← e4, show H = K from Units.ext (e1.trans e3.symm)]

lemma Mt.one (f : G →* PGL(2, F)) : Mt f 1 1 0 0 1 := ⟨1, by ext i j; fin_cases i <;> fin_cases j <;> rfl, by simp⟩

lemma Mt.congr {g : G} {p q r t p' q' r' t' : F} (h : Mt f g p q r t) (h1 : p' = p)
    (h2 : q' = q) (h3 : r' = r) (h4 : t' = t) : Mt f g p' q' r' t' := by subst h1 h2 h3 h4; exact h
end

/-- The dense family. The squares of `F` are the powers of `s`, and `-1` is not a square. -/
structure Fam (f : G →* PGL(2, F)) (a b c : G) (s : F) : Prop where
  inj : Function.Injective f
  two : (2 : F) ≠ 0
  ma : Mt f a 1 0 1 (-1)
  mb : Mt f b 0 1 1 0
  mc : Mt f c 0 s 1 0
  s0 : s ≠ 0
  s1 : s ≠ 1
  gen : Subgroup.closure {a, b, c} = ⊤
  pw : ∀ x : F, x ≠ 0 → ∃ i : ℕ, s ^ i = x * x
  sq : ∃ w, s = w * w
  neg : ∀ w : F, w * w ≠ -1
  dich : ∀ x : F, x ≠ 0 → ∃ w, w ≠ 0 ∧ (x = w * w ∨ x = -(w * w))

/-- `P₁Q₂ - P₂Q₁` -/
def bk (P Q : F × F) : F := P.1 * Q.2 - P.2 * Q.1

/-- a nonzero square -/
def Sq (x : F) : Prop := ∃ w, w ≠ 0 ∧ x = w * w

lemma Sq.ne {x : F} (h : Sq x) : x ≠ 0 := by obtain ⟨w, h1, rfl⟩ := h; exact mul_ne_zero h1 h1

lemma Sq.mul {x y : F} (h : Sq x) (h' : Sq y) : Sq (x * y) := by
  obtain ⟨w, h1, rfl⟩ := h
  obtain ⟨z, h2, rfl⟩ := h'
  exact ⟨w * z, mul_ne_zero h1 h2, by ring⟩

lemma Sq.div {x y : F} (h : Sq x) (h' : Sq y) : Sq (x / y) := by
  obtain ⟨w, h1, rfl⟩ := h
  obtain ⟨z, h2, rfl⟩ := h'
  exact ⟨w / z, div_ne_zero h1 h2, by field_simp⟩

lemma Sq.self {x : F} (h : x ≠ 0) : Sq (x * x) := ⟨x, h, rfl⟩

namespace Fam

variable {f : G →* PGL(2, F)} {a b c : G} {s : F} (K : Fam f a b c s)
include K


lemma a2 : a * a = 1 := ((K.ma.mul K.ma).congr (p' := 1) (q' := 0) (r' := 0) (t' := 1) (by ring) (by ring) (by ring)
  (by ring)).eq K.inj (.one f)
lemma b2 : b * b = 1 := ((K.mb.mul K.mb).congr (p' := 1) (q' := 0) (r' := 0) (t' := 1) (by ring) (by ring) (by ring)
  (by ring)).eq K.inj (.one f)
lemma c2 : c * c = 1 := ((K.mc.mul K.mc).smul (p' := 1) (q' := 0) (r' := 0) (t' := 1) (inv_ne_zero K.s0) (by
  have := K.s0; field_simp; simp) (by ring) (by ring) (by have := K.s0; field_simp; simp)).eq K.inj (.one f)

lemma bcm : Mt f (b * c) 1 0 0 s := (K.mb.mul K.mc).congr (by ring) (by ring) (by ring) (by ring)

lemma pow (i : ℕ) : Mt f ((b * c) ^ i) 1 0 0 (s ^ i) := by
  induction i with
  | zero => simpa using Mt.one f
  | succ i ih => rw [pow_succ]; exact (ih.mul K.bcm).congr (by ring) (by ring) (by ring) (by ring)

lemma pow_eq_one (i : ℕ) : (b * c) ^ i = 1 ↔ s ^ i = 1 := by
  constructor
  · intro h
    have h1 := K.pow i
    rw [h] at h1
    obtain ⟨k, -, h2, -, -, h3⟩ := (Mt.one f).conv h1
    rw [h3, ← h2]
  · intro h
    exact ((K.pow i).congr rfl rfl rfl h.symm).eq K.inj (.one f)

lemma order : orderOf (b * c) = orderOf s := orderOf_eq_orderOf_iff.2 K.pow_eq_one

lemma ab3 : (a * b) ^ 3 = 1 := by
  have h1 := K.ma.mul K.mb
  rw [pow_succ, pow_two]
  exact (((h1.mul h1).mul h1).smul (p' := 1) (q' := 0) (r' := 0) (t' := 1) (k := -1) (by simp) (by ring) (by ring)
    (by ring) (by ring)).eq K.inj (.one f)

variable [Finite G]

/-- The elements of `D`. -/
lemma mem_D {x : G} : x ∈ Subgroup.closure ({b, c} : Set G) ↔ ∃ i : ℕ, x = (b * c) ^ i ∨ x = (b * c) ^ i * b := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  constructor
  · intro h
    rw [mem_dihedral K.b2 K.c2] at h
    obtain ⟨n, h⟩ := h
    have m0 := orderOf_pos (b * c)
    have key : ∀ n : ℤ, ∃ i : ℕ, (b * c) ^ n = (b * c) ^ i := fun n =>
      ⟨(n % orderOf (b * c)).toNat, by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), zpow_mod_orderOf]⟩
    rcases h with rfl | rfl
    · obtain ⟨i, hi⟩ := key n; exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := key (n - 1)
      refine ⟨i, Or.inr ?_⟩
      have : (b * c)⁻¹ = c * b := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left K.b2, inv_eq_of_mul_eq_one_left K.c2]
      rw [← hi, zpow_sub_one, this, mul_assoc, mul_assoc c b b, K.b2, mul_one]
  · rintro ⟨i, rfl | rfl⟩
    · exact Subgroup.pow_mem _ (Subgroup.mul_mem _ hb hc) _
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ hb hc) _) hb

/-- `D ∩ aDa = 1` -/
lemma free (x : G) (hx : x ∈ Subgroup.closure ({b, c} : Set G)) (h : a * x * a ∈ Subgroup.closure ({b, c} : Set G)) : x = 1 := by
  obtain ⟨i, rfl | rfl⟩ := K.mem_D.1 hx
  · have h1 := (K.ma.mul (K.pow i)).mul K.ma
    obtain ⟨j, h2 | h2⟩ := K.mem_D.1 h
    · have h3 := K.pow j
      rw [← h2] at h3
      obtain ⟨k, k0, -, -, h4, -⟩ := h1.conv h3
      rw [K.pow_eq_one]
      have := (mul_eq_zero.1 h4.symm).resolve_left k0
      linear_combination -this
    · have h3 := (K.pow j).mul K.mb
      rw [← h2] at h3
      obtain ⟨k, k0, h4, -⟩ := h1.conv h3
      exact absurd h4 (by simpa [eq_comm] using k0)
  · have h1 := (K.ma.mul ((K.pow i).mul K.mb)).mul K.ma
    obtain ⟨j, h2 | h2⟩ := K.mem_D.1 h
    · have h3 := K.pow j
      rw [← h2] at h3
      obtain ⟨k, k0, -, h4, -⟩ := h1.conv h3
      exact absurd h4 (by simpa using k0)
    · have h3 := (K.pow j).mul K.mb
      rw [← h2] at h3
      obtain ⟨k, k0, h4, -⟩ := h1.conv h3
      exact absurd h4 (by simpa [eq_comm] using k0)

/-- The point `z` is the pair of the lines through `P` and `Q`. -/
def _root_.Pgl2.On (f : G →* PGL(2, F)) (b c : G) (P Q : F × F) (z : G ⧸ Subgroup.closure ({b, c} : Set G)) : Prop :=
  ∃ g : G, (g : G ⧸ Subgroup.closure ({b, c} : Set G)) = z ∧ ∃ x y : F, Sq (x * y * bk P Q) ∧ Mt f g (x * P.1) (y * Q.1) (x * P.2) (y * Q.2)

omit K [Finite G] in
lemma _root_.Pgl2.On.smul {P Q : F × F} {z : G ⧸ Subgroup.closure ({b, c} : Set G)} (h : On f b c P Q z) {l k : F} (hl : l ≠ 0) (hk : k ≠ 0)
    {P' Q' : F × F} (h1 : P = l • P') (h2 : Q = k • Q') : On f b c P' Q' z := by
  obtain ⟨g, hg, x, y, h3, h4⟩ := h
  subst h1 h2
  refine ⟨g, hg, x * l, y * k, ?_, h4.congr ?_ ?_ ?_ ?_⟩
  · convert h3 using 1; simp [bk]; ring
  all_goals simp; ring

/-- the point `D` -/
lemma on_one : On f b c (1, 0) (0, 1) ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) :=
  ⟨1, rfl, 1, 1, ⟨1, one_ne_zero, by simp [bk]⟩, (Mt.one f).congr (by simp) (by simp) (by simp) (by simp)⟩

/-- A pair of lines is one point. -/
lemma on_uniq {P Q : F × F} {z z' : G ⧸ Subgroup.closure ({b, c} : Set G)} (h : On f b c P Q z) (h' : On f b c P Q z') : z = z' := by
  obtain ⟨g, rfl, x, y, h1, h2⟩ := h
  obtain ⟨g', rfl, x', y', h1', h2'⟩ := h'
  have hxy := h1.ne
  have hxy' := h1'.ne
  have x0 : x ≠ 0 := by rintro rfl; simp at hxy
  have y0 : y ≠ 0 := by rintro rfl; simp at hxy
  have x0' : x' ≠ 0 := by rintro rfl; simp at hxy'
  have b0 : bk P Q ≠ 0 := right_ne_zero_of_mul hxy
  obtain ⟨w, w0, h3⟩ : Sq (y' * x / (y * x')) := by
    have h4 := (h1.mul h1').div (Sq.self (mul_ne_zero b0 (mul_ne_zero y0 x0')))
    convert h4 using 1; field_simp
  obtain ⟨i, hi⟩ := K.pw w w0
  have h5 : g * (b * c) ^ i = g' := by
    refine Mt.eq K.inj ((h2.mul (K.pow i)).smul (k := x' / x) (div_ne_zero x0' x0) ?_ ?_ ?_ ?_) h2'
    all_goals (try rw [hi, ← h3]); field_simp; try ring
  rw [← h5]
  exact (QuotientGroup.mk_mul_of_mem _ (K.mem_D.2 ⟨i, Or.inl rfl⟩)).symm

/-- **A hexagon is a positively oriented triple of lines.** -/
lemma step {P Q R : F × F} {z : G ⧸ Subgroup.closure ({b, c} : Set G)} (h : On f b c P Q z) (ho : Sq (bk P Q * bk Q R * bk R P)) :
    ∃ e : G, (e : G ⧸ Subgroup.closure ({b, c} : Set G)) = z ∧ On f b c Q R (e * a : G) ∧ On f b c R P (e * b * a : G) := by
  obtain ⟨g, rfl, x, y, ⟨u, u0, h1⟩, h2⟩ := h
  obtain ⟨w, w0, h3⟩ := ho
  have hxy := h2.det
  have x0 : x ≠ 0 := by rintro rfl; simp at hxy
  have y0 : y ≠ 0 := by rintro rfl; simp at hxy
  have h0 : bk P Q * bk Q R * bk R P ≠ 0 := by rw [h3]; exact mul_ne_zero w0 w0
  have b1 : bk P Q ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have b2 : bk Q R ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have b3 : bk R P ≠ 0 := right_ne_zero_of_mul h0
  -- `R = α x P + β y Q`
  set al := -bk Q R / (x * bk P Q) with hal
  set be := -bk R P / (y * bk P Q) with hbe
  have al0 : al ≠ 0 := div_ne_zero (neg_ne_zero.2 b2) (mul_ne_zero x0 b1)
  have be0 : be ≠ 0 := div_ne_zero (neg_ne_zero.2 b3) (mul_ne_zero y0 b1)
  have r1 : R.1 = al * (x * P.1) + be * (y * Q.1) := by
    rw [hal, hbe]; field_simp; simp only [bk]; ring
  have r2 : R.2 = al * (x * P.2) + be * (y * Q.2) := by
    rw [hal, hbe]; field_simp; simp only [bk]; ring
  have e1 : bk Q R = -(al * x * bk P Q) := by rw [hal]; field_simp
  have e2 : bk R P = -(be * y * bk P Q) := by rw [hbe]; field_simp
  -- `σ = β / α` is a square
  obtain ⟨t, t0, ht⟩ : Sq (be / al) := by
    refine ⟨w / (al * u * bk P Q), div_ne_zero w0 (mul_ne_zero (mul_ne_zero al0 u0) b1), ?_⟩
    field_simp
    rw [e1, e2] at h3
    have h1' : u ^ 2 = x * y * bk P Q := by rw [h1]; ring
    rw [show w ^ 2 = w * w by ring, ← h3, h1']; ring
  obtain ⟨i, hi⟩ := K.pw t t0
  have hs : s ^ i = be / al := hi.trans ht.symm
  have m1 := h2.mul (K.pow i)
  rw [hs] at m1
  refine ⟨g * (b * c) ^ i, QuotientGroup.mk_mul_of_mem _ (K.mem_D.2 ⟨i, Or.inl rfl⟩), ?_, ?_⟩
  · refine ⟨g * (b * c) ^ i * a * b, QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp)),
      -(be / al * y), 1 / al, ⟨t * u, mul_ne_zero t0 u0, ?_⟩, ((m1.mul K.ma).mul K.mb).congr ?_ ?_ ?_ ?_⟩
    · rw [e1, show t * u * (t * u) = (t * t) * (u * u) by ring, ← ht, ← h1]; field_simp
    · ring
    · rw [r1]; field_simp; ring
    · ring
    · rw [r2]; field_simp; ring
  · refine ⟨g * (b * c) ^ i * b * a, rfl, 1 / al, -x, ⟨t * u, mul_ne_zero t0 u0, ?_⟩, ((m1.mul K.mb).mul K.ma).congr ?_ ?_ ?_ ?_⟩
    · rw [e2, show t * u * (t * u) = (t * t) * (u * u) by ring, ← ht, ← h1]; field_simp
    · rw [r1]; field_simp; ring
    · ring
    · rw [r2]; field_simp; ring
    · ring

/-- Every point is a pair of lines. -/
lemma exists_on (z : G ⧸ Subgroup.closure ({b, c} : Set G)) : ∃ P Q : F × F, bk P Q ≠ 0 ∧ On f b c P Q z := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨p, q, r, t, h⟩ := exists_Mt f g
  obtain ⟨w, w0, h1 | h1⟩ := K.dich _ h.det
  · refine ⟨(p, r), (q, t), ?_, g, rfl, 1, 1, ⟨w, w0, ?_⟩, by simpa using h⟩
    · have := h.det; simp only [bk]; intro h'; apply this; linear_combination h'
    · simp only [bk]; linear_combination h1
  · refine ⟨(q, t), (p, r), ?_, g * b, QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp)), 1, 1,
      ⟨w, w0, ?_⟩, (h.mul K.mb).congr ?_ ?_ ?_ ?_⟩
    · have := h.det; simp only [bk]; intro h'; apply this; linear_combination -h'
    · simp only [bk]; linear_combination -h1
    all_goals simp

/-- The pair of lines is determined by the point. -/
lemma on_conv {P Q P' Q' : F × F} {z : G ⧸ Subgroup.closure ({b, c} : Set G)} (h : On f b c P Q z) (h' : On f b c P' Q' z) :
    bk P P' = 0 ∧ bk Q Q' = 0 := by
  obtain ⟨g, rfl, x, y, h1, h2⟩ := h
  obtain ⟨g', hg, x', y', h1', h2'⟩ := h'
  have hd := h2'.det
  have x0' : x' ≠ 0 := by rintro rfl; simp at hd
  have y0' : y' ≠ 0 := by rintro rfl; simp at hd
  have h3 := QuotientGroup.eq.1 hg.symm
  obtain ⟨i, h4 | h4⟩ := K.mem_D.1 h3
  · have h5 := h2.mul (K.pow i)
    rw [← h4, mul_inv_cancel_left] at h5
    obtain ⟨k, k0, e1, e2, e3, e4⟩ := h5.conv h2'
    constructor
    · refine (mul_eq_zero.1 (?_ : x' * bk P P' = 0)).resolve_left x0'
      simp only [bk]; linear_combination P.1 * e3 - P.2 * e1
    · refine (mul_eq_zero.1 (?_ : y' * bk Q Q' = 0)).resolve_left y0'
      simp only [bk]; linear_combination Q.1 * e4 - Q.2 * e2
  · exfalso
    have h5 := h2.mul ((K.pow i).mul K.mb)
    rw [← h4, mul_inv_cancel_left] at h5
    obtain ⟨k, k0, e1, e2, e3, e4⟩ := h5.conv h2'
    obtain ⟨w, w0, hw⟩ := h1
    obtain ⟨w', w0', hw'⟩ := h1'
    obtain ⟨v, hv⟩ := K.sq
    have v0 : v ^ i ≠ 0 := pow_ne_zero _ (by rintro rfl; exact K.s0 (by rw [hv, mul_zero]))
    refine K.neg (w' / (k * v ^ i * w)) ?_
    have h6 : w' * w' = -(k * k * (v ^ i * v ^ i) * (w * w)) := by
      rw [← hw, ← hw', ← mul_pow, ← hv]
      simp only [bk]
      linear_combination (y' * Q'.2) * e1 - (y' * Q'.1) * e3 + (k * (x * P.1 * 0 + y * Q.1 * s ^ i)) * e4 -
        (k * (x * P.2 * 0 + y * Q.2 * s ^ i)) * e2
    field_simp
    linear_combination h6

end Fam

end Pgl2
