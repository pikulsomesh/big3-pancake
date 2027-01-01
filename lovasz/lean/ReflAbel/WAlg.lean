import ReflAbel.Curve

/-! The general case: `X = s²` and `Z = aXa` commute, and `ω = (Xba)³` may be different from 1. The points are
`ω^h Zⁱ D`, `ω^h Xⁱ a D` and `ω^h Xⁱ ba D`; the number `h` is called the height. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open ReflAbel (X Z gg)

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {u : ℤ} {t o : ℕ}

/-- The voltage. -/
def om (a b c : G) : G := gg a b c ^ 3

/-- The setting. -/
structure Tor (a b c r : G) (D : Subgroup G) (χ : G →* ℤˣ) (u : ℤ) (t o : ℕ) : Prop where
  H : Pts a b c D
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  rD : r ∈ D
  ar : a * r = r * a
  rr : r * r = 1
  cr : c = X b c ^ u * r
  com : Commute (X b c) (Z a b c)
  rel : b * Z a b c * b = (X b c)⁻¹ * om a b c * Z a b c
  wX : Commute (om a b c) (X b c)
  wZ : Commute (om a b c) (Z a b c)
  aw : a * om a b c * a = (om a b c)⁻¹
  bw : b * om a b c * b = (om a b c)⁻¹
  cw : c * om a b c * c = (om a b c)⁻¹
  free : ∀ y ∈ D, χ y = 1 → a * y * a ∈ D → y = 1
  ord : orderOf (c * b) = 2 * t
  t2 : 2 ≤ t
  ow : orderOf (om a b c) = o
  odd : Odd o
  ot : o ∣ t
  ou : (o : ℤ) ∣ 2 * u - 1

namespace Tor
variable (T : Tor a b c r D χ u t o)
include T

/-! ### Conjugation -/

lemma conj_zpow {g y w : G} (hg : g * g = 1) (h : g * y * g = w) (i : ℤ) : g * y ^ i = w ^ i * g := by
  have e : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
  have h1 : g * y * g⁻¹ = w := by rw [e, h]
  rw [← h1, _root_.conj_zpow]
  simp [mul_assoc]

lemma bXb : b * X b c * b = (X b c)⁻¹ := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  simp only [X, pow_two, mul_inv_rev, h1, h2, mul_assoc]
  rw [T.H.b2, mul_one]

lemma cXc : c * X b c * c = (X b c)⁻¹ := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  simp only [X, pow_two, mul_inv_rev, h1, h2, ← mul_assoc]
  rw [T.H.c2, one_mul]

lemma aZa : a * Z a b c * a = X b c := by
  simp only [Z, ← mul_assoc]
  rw [T.H.a2, one_mul, mul_assoc, T.H.a2, mul_one]; rfl

lemma a_X (i : ℤ) : a * X b c ^ i = Z a b c ^ i * a := T.conj_zpow T.H.a2 rfl i
lemma a_Z (i : ℤ) : a * Z a b c ^ i = X b c ^ i * a := T.conj_zpow T.H.a2 T.aZa i
lemma b_X (i : ℤ) : b * X b c ^ i = X b c ^ (-i) * b := by
  rw [T.conj_zpow T.H.b2 T.bXb i, inv_zpow, zpow_neg]
lemma c_X (i : ℤ) : c * X b c ^ i = X b c ^ (-i) * c := by
  rw [T.conj_zpow T.H.c2 T.cXc i, inv_zpow, zpow_neg]
lemma a_w (i : ℤ) : a * om a b c ^ i = om a b c ^ (-i) * a := by
  rw [T.conj_zpow T.H.a2 T.aw i, inv_zpow, zpow_neg]
lemma b_w (i : ℤ) : b * om a b c ^ i = om a b c ^ (-i) * b := by
  rw [T.conj_zpow T.H.b2 T.bw i, inv_zpow, zpow_neg]
lemma c_w (i : ℤ) : c * om a b c ^ i = om a b c ^ (-i) * c := by
  rw [T.conj_zpow T.H.c2 T.cw i, inv_zpow, zpow_neg]
lemma XZ (i j : ℤ) : X b c ^ i * Z a b c ^ j = Z a b c ^ j * X b c ^ i := T.com.zpow_zpow i j
lemma Xw (i j : ℤ) : X b c ^ i * om a b c ^ j = om a b c ^ j * X b c ^ i := (T.wX.zpow_zpow j i).symm
lemma Zw (i j : ℤ) : Z a b c ^ i * om a b c ^ j = om a b c ^ j * Z a b c ^ i := (T.wZ.zpow_zpow j i).symm
lemma b_Z (i : ℤ) : b * Z a b c ^ i = X b c ^ (-i) * om a b c ^ i * Z a b c ^ i * b := by
  have h1 : Commute ((X b c)⁻¹ * om a b c) (Z a b c) := T.com.inv_left.mul_left T.wZ
  rw [T.conj_zpow T.H.b2 T.rel i, h1.mul_zpow, (T.wX.symm.inv_left).mul_zpow, inv_zpow, zpow_neg]

lemma r_eq : r = X b c ^ (-u) * c := by
  have h := congrArg (fun w => X b c ^ (-u) * w) T.cr
  rw [show X b c ^ (-u) * c = X b c ^ (-u) * (X b c ^ u * r) from h, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]

lemma c_Z (i : ℤ) : c * Z a b c ^ i = Z a b c ^ (-i) * c := by
  have h1 : r * X b c ^ i = X b c ^ (-i) * r := by
    conv_lhs => rw [T.r_eq]
    conv_rhs => rw [T.r_eq]
    rw [mul_assoc, T.c_X, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm]
  have h2 : r * Z a b c ^ i = Z a b c ^ (-i) * r := by
    have h3 : Z a b c ^ i = a * X b c ^ i * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
    have h4 : Z a b c ^ (-i) = a * X b c ^ (-i) * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
    rw [h3, h4, ← mul_assoc, ← mul_assoc, ← T.ar, mul_assoc a r, h1]
    simp only [mul_assoc]; rw [T.ar]
  have h5 : c * Z a b c ^ i = X b c ^ u * (r * Z a b c ^ i) := by rw [← mul_assoc, ← T.cr]
  rw [h5, h2, ← mul_assoc, T.XZ, mul_assoc, ← T.cr]

lemma XD (i : ℤ) : X b c ^ i ∈ D := D.zpow_mem (D.pow_mem (D.mul_mem T.H.c_mem T.H.b_mem) 2) i

lemma chiX (i : ℤ) : χ (X b c ^ i) = 1 := by
  rw [map_zpow, X, map_pow, map_mul, T.xb, T.xc]; simp
lemma chiZ (i : ℤ) : χ (Z a b c ^ i) = 1 := by
  have h3 : Z a b c ^ i = a * X b c ^ i * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
  rw [h3, map_mul, map_mul, T.chiX, T.xa]; simp
lemma chiw (i : ℤ) : χ (om a b c ^ i) = 1 := by
  have h := T.chiX 1
  rw [zpow_one] at h
  rw [map_zpow, om, map_pow, gg, map_mul, map_mul, h, T.xa, T.xb]; simp

lemma ordX : orderOf (X b c) = t := by
  rw [X, orderOf_pow' _ two_ne_zero, T.ord, Nat.gcd_eq_right ⟨t, rfl⟩, Nat.mul_div_cancel_left _ two_pos]

lemma X_one {i : ℤ} : X b c ^ i = 1 ↔ (t : ℤ) ∣ i := by rw [← orderOf_dvd_iff_zpow_eq_one, T.ordX]

lemma w_one {i : ℤ} : om a b c ^ i = 1 ↔ (o : ℤ) ∣ i := by rw [← orderOf_dvd_iff_zpow_eq_one, T.ow]

lemma Z_one {i : ℤ} : Z a b c ^ i = 1 ↔ (t : ℤ) ∣ i := by
  have h3 : Z a b c ^ i = a * X b c ^ i * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
  rw [← T.X_one, h3]
  constructor
  · intro h
    have h5 : X b c ^ i = a * (a * X b c ^ i * a) * a := by
      simp only [mul_assoc]; rw [T.H.a2, mul_one, ← mul_assoc, T.H.a2, one_mul]
    rw [h5, h, mul_one, T.H.a2]
  · intro h; rw [h, mul_one, T.H.a2]

lemma Z_mem {i : ℤ} : Z a b c ^ i ∈ D ↔ (t : ℤ) ∣ i := by
  have h3 : Z a b c ^ i = a * X b c ^ i * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
  constructor
  · intro h; rw [h3] at h; exact T.X_one.1 (T.free _ (T.XD i) (T.chiX i) h)
  · intro h; rw [T.Z_one.2 h]; exact D.one_mem

/-- `b` inverts the rotations. -/
lemma b_rot {y : G} (hy : y ∈ D) (h : χ y = 1) : b * y * b = y⁻¹ := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  have hy' : y ∈ Subgroup.closure {c, b} := by rw [Set.pair_comm]; rwa [T.H.D_eq] at hy
  have h4 : ∀ l : ℤ, b * (c * b) ^ l * b = ((c * b) ^ l)⁻¹ := fun l => by
    have : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
      rw [h1, mul_inv_rev, h1, h2, mul_assoc, mul_assoc c, T.H.b2, mul_one]
    have h4 := _root_.conj_zpow (i := l) (a := b) (b := c * b)
    rw [this, h1] at h4
    rw [← h4, inv_zpow]
  obtain ⟨l, rfl | rfl⟩ := mem_dihedral T.H.c2 T.H.b2 hy'
  · exact h4 l
  · rw [map_mul, map_zpow, map_mul, T.xb, T.xc] at h
    simp at h

/-- The normal subgroup meets `D` only in the powers of `X`. -/
lemma wZ_mem {h i : ℤ} : om a b c ^ h * Z a b c ^ i ∈ D ↔ (t : ℤ) ∣ i ∧ (o : ℤ) ∣ h := by
  constructor
  · intro hy
    have e := T.b_rot hy (by rw [map_mul, T.chiw, T.chiZ, one_mul])
    have e1 : b * (om a b c ^ h * Z a b c ^ i) * b = om a b c ^ (-h) * (X b c ^ (-i) * om a b c ^ i * Z a b c ^ i) := by
      rw [← mul_assoc, T.b_w, mul_assoc _ b, T.b_Z]; simp only [mul_assoc]; rw [T.H.b2, mul_one]
    have e2 : X b c ^ (-i) * om a b c ^ i * Z a b c ^ (2 * i) = 1 := by
      rw [e1, mul_inv_rev, ← zpow_neg, ← zpow_neg, T.Zw, mul_right_inj] at e
      rw [two_mul, zpow_add, ← mul_assoc, e, ← zpow_add, neg_add_cancel, zpow_zero]
    have e3 : Z a b c ^ (-i) * om a b c ^ (-i) * X b c ^ (2 * i) = 1 := by
      have := congrArg (fun y => a * y * a) e2
      simp only [mul_one, T.H.a2] at this
      rw [← this]
      simp only [← mul_assoc]
      rw [T.a_X, mul_assoc (Z a b c ^ (-i)) a, T.a_w, ← mul_assoc, mul_assoc _ a, T.a_Z, ← mul_assoc, mul_assoc _ a a, T.H.a2, mul_one]
    have e4 : X b c ^ i * Z a b c ^ i = 1 := by
      have : X b c ^ i * Z a b c ^ i = (X b c ^ (-i) * om a b c ^ i * Z a b c ^ (2 * i)) *
          (Z a b c ^ (-i) * om a b c ^ (-i) * X b c ^ (2 * i)) := by
        calc X b c ^ i * Z a b c ^ i = X b c ^ (-i) * (X b c ^ (2 * i) * Z a b c ^ i) := by
              rw [← mul_assoc, ← zpow_add]; congr 2; ring
          _ = X b c ^ (-i) * (Z a b c ^ i * X b c ^ (2 * i)) := by rw [T.XZ]
          _ = X b c ^ (-i) * (om a b c ^ i * (Z a b c ^ i * om a b c ^ (-i))) * X b c ^ (2 * i) := by
              rw [T.Zw, ← mul_assoc (om a b c ^ i), ← zpow_add, add_neg_cancel, zpow_zero, one_mul, mul_assoc]
          _ = X b c ^ (-i) * om a b c ^ i * (Z a b c ^ (2 * i) * Z a b c ^ (-i)) * om a b c ^ (-i) * X b c ^ (2 * i) := by
              rw [← zpow_add, show 2 * i + -i = i by ring]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [this, e2, e3, one_mul]
    have h1 : (t : ℤ) ∣ i := by
      rw [← T.Z_mem, ← inv_eq_of_mul_eq_one_right e4]; exact D.inv_mem (T.XD i)
    refine ⟨h1, ?_⟩
    rw [T.Z_one.2 h1, mul_one] at hy
    refine T.w_one.1 (T.free _ hy (T.chiw h) ?_)
    rw [T.a_w, mul_assoc, T.H.a2, mul_one, zpow_neg]; exact D.inv_mem hy
  · rintro ⟨h1, h2⟩; rw [T.Z_one.2 h1, T.w_one.2 h2, one_mul]; exact D.one_mem

/-! ### The points -/

lemma e_ca : c * a = X b c ^ u * a * r := by
  conv_lhs => rw [T.cr]
  rw [mul_assoc, ← T.ar, mul_assoc]

lemma e_cba : c * b * a = X b c ^ (1 - u) * (b * a) * r := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  have e : c * b = X b c * (b * c) := by
    simp only [X, pow_two]
    rw [show b * c = (c * b)⁻¹ by rw [mul_inv_rev, h1, h2], mul_inv_cancel_right]
  calc c * b * a = X b c * b * (c * a) := by rw [e]; simp only [mul_assoc]
    _ = X b c * (b * X b c ^ u) * a * r := by rw [T.e_ca]; simp only [mul_assoc]
    _ = _ := by rw [T.b_X, sub_eq_add_neg, zpow_add, zpow_one]; simp only [mul_assoc]

omit T in
/-- The three classes of points. -/
def P (a b c : G) (D : Subgroup G) (i h : ℤ) : G ⧸ D := (om a b c ^ h * Z a b c ^ i : G)
omit T in
def Q (a b c : G) (D : Subgroup G) (i h : ℤ) : G ⧸ D := (om a b c ^ h * (X b c ^ i * a) : G)
omit T in
def R (a b c : G) (D : Subgroup G) (i h : ℤ) : G ⧸ D := (om a b c ^ h * (X b c ^ i * (b * a)) : G)

omit T in
/-- A hexagon. -/
def el (a b c : G) (i j h : ℤ) : G := om a b c ^ h * (Z a b c ^ i * X b c ^ j)

lemma p0 (i j h : ℤ) : ((el a b c i j h : G) : G ⧸ D) = P a b c D i h := by
  rw [el, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ (T.XD j)

lemma el_a (i j h : ℤ) : el a b c i j h * a = om a b c ^ h * (X b c ^ j * a) * X b c ^ i := by
  rw [el, ← T.XZ, mul_assoc, mul_assoc _ _ a, ← T.a_X]; simp only [mul_assoc]

lemma q0 (i j h : ℤ) : ((el a b c i j h * a : G) : G ⧸ D) = Q a b c D j h := by
  rw [T.el_a]; exact QuotientGroup.mk_mul_of_mem _ (T.XD i)

lemma el_ba (i j h : ℤ) : el a b c i j h * b * a = om a b c ^ (h - i) * (X b c ^ (i + j) * (b * a)) * X b c ^ i := by
  have h1 : b * a * X b c ^ i = X b c ^ (-i) * om a b c ^ i * Z a b c ^ i * (b * a) := by
    rw [mul_assoc, T.a_X, ← mul_assoc, T.b_Z]; simp only [mul_assoc]
  calc el a b c i j h * b * a = om a b c ^ h * (Z a b c ^ i * X b c ^ j) * (b * a) := by rw [el]; simp only [mul_assoc]
    _ = om a b c ^ h * (X b c ^ j * Z a b c ^ i) * (b * a) := by rw [T.XZ]
    _ = om a b c ^ (h - i) * (om a b c ^ i * (X b c ^ (i + j) * X b c ^ (-i))) * Z a b c ^ i * (b * a) := by
        rw [← zpow_add, ← mul_assoc (om a b c ^ (h - i)), ← zpow_add, sub_add_cancel, show i + j + -i = j by ring]
        simp only [mul_assoc]
    _ = om a b c ^ (h - i) * (X b c ^ (i + j) * (X b c ^ (-i) * om a b c ^ i * Z a b c ^ i * (b * a))) := by
        have e : om a b c ^ i * (X b c ^ (i + j) * X b c ^ (-i)) = X b c ^ (i + j) * (X b c ^ (-i) * om a b c ^ i) := by
          rw [← mul_assoc (X b c ^ (i + j)), ← zpow_add, T.Xw]
        rw [e]; simp only [mul_assoc]
    _ = _ := by rw [← h1]; simp only [mul_assoc]

lemma r0 (i j h : ℤ) : ((el a b c i j h * b * a : G) : G ⧸ D) = R a b c D (i + j) (h - i) := by
  rw [T.el_ba]; exact QuotientGroup.mk_mul_of_mem _ (T.XD i)

omit T in
/-- Left multiplication. -/
lemma smul {g x y : G} : ((g * x : G) : G ⧸ D) = (g * y : G) ↔ (x : G ⧸ D) = y := by
  rw [QuotientGroup.eq, QuotientGroup.eq]; congr! 1; group

omit T in
lemma smulw {x : G} {h h' : ℤ} {y : G} : ((om a b c ^ h * x : G) : G ⧸ D) = (om a b c ^ h' * y : G) ↔
    (x : G ⧸ D) = (om a b c ^ (h' - h) * y : G) := by
  rw [← smul (g := om a b c ^ h) (y := om a b c ^ (h' - h) * y), ← mul_assoc, ← zpow_add, add_sub_cancel]

lemma P_eq {i j h h' : ℤ} : P a b c D i h = P a b c D j h' ↔ (t : ℤ) ∣ i - j ∧ (o : ℤ) ∣ h - h' := by
  rw [P, P, smulw, QuotientGroup.eq, ← zpow_neg, ← mul_assoc, T.Zw, mul_assoc, ← zpow_add, T.wZ_mem, ← dvd_neg, ← dvd_neg (b := h' - h)]
  congr! 2 <;> ring

/-- `a` exchanges the first two classes. -/
lemma aQ (i h : ℤ) : a * (om a b c ^ h * (X b c ^ i * a)) = om a b c ^ (-h) * Z a b c ^ i := by
  rw [← mul_assoc, T.a_w, mul_assoc, ← mul_assoc a, T.a_X, mul_assoc _ a a, T.H.a2, mul_one]
lemma aP (i h : ℤ) : a * (om a b c ^ h * Z a b c ^ i) = om a b c ^ (-h) * (X b c ^ i * a) := by
  rw [← mul_assoc, T.a_w, mul_assoc, T.a_Z]
lemma aR (i h : ℤ) : ((a * (om a b c ^ h * (X b c ^ i * (b * a))) : G) : G ⧸ D) = R a b c D i (-h - i) := by
  have h1 := T.r0 i 0 (-h)
  rw [add_zero] at h1
  rw [← h1, el, zpow_zero, mul_one, ← mul_assoc, T.a_w, mul_assoc, ← mul_assoc a, T.a_X,
    show om a b c ^ (-h) * (Z a b c ^ i * a * (b * a)) = om a b c ^ (-h) * Z a b c ^ i * (a * b * a) by simp only [mul_assoc],
    T.H.braid, show om a b c ^ (-h) * Z a b c ^ i * (b * a * b) = om a b c ^ (-h) * Z a b c ^ i * b * a * b by
      simp only [mul_assoc], T.H.pb]
lemma bQ (i h : ℤ) : b * (om a b c ^ h * (X b c ^ i * a)) = om a b c ^ (-h) * (X b c ^ (-i) * (b * a)) := by
  rw [← mul_assoc, T.b_w, mul_assoc, ← mul_assoc b, T.b_X]; simp only [mul_assoc]
lemma bR (i h : ℤ) : b * (om a b c ^ h * (X b c ^ i * (b * a))) = om a b c ^ (-h) * (X b c ^ (-i) * a) := by
  rw [← mul_assoc, T.b_w, mul_assoc, ← mul_assoc b, T.b_X, mul_assoc, ← mul_assoc b b, T.H.b2, one_mul]
lemma bP (i h : ℤ) : ((b * (om a b c ^ h * Z a b c ^ i) : G) : G ⧸ D) = P a b c D i (i - h) := by
  rw [← mul_assoc, T.b_w, mul_assoc, T.b_Z, ← mul_assoc, T.H.pb, ← T.p0 i (-i), el]
  congr 1
  rw [← T.XZ, T.Xw, show i - h = -h + i by ring, zpow_add]; simp only [mul_assoc]

lemma Q_eq {i j h h' : ℤ} : Q a b c D i h = Q a b c D j h' ↔ (t : ℤ) ∣ i - j ∧ (o : ℤ) ∣ h - h' := by
  have h1 := T.P_eq (i := i) (j := j) (h := -h) (h' := -h')
  rw [P, P, ← T.aQ, ← T.aQ, smul] at h1
  rw [Q, Q, h1, show -h - -h' = -(h - h') by ring, dvd_neg]

lemma R_eq {i j h h' : ℤ} : R a b c D i h = R a b c D j h' ↔ (t : ℤ) ∣ i - j ∧ (o : ℤ) ∣ h - h' := by
  have h1 := T.Q_eq (i := -i) (j := -j) (h := -h) (h' := -h')
  rw [Q, Q, ← T.bR, ← T.bR, smul] at h1
  rw [R, R, h1, show -h - -h' = -(h - h') by ring, dvd_neg, show -i - -j = -(i - j) by ring, dvd_neg]

/-- An element of `D` sends `X` to an element of `D`. -/
lemma conj_mem {d w : G} (hd : d ∈ D) (h : d * X b c = w * d) : w ∈ D := by
  have : w = d * X b c * d⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [this]
  exact D.mul_mem (D.mul_mem hd (by have := T.XD 1; rwa [zpow_one] at this)) (D.inv_mem hd)

lemma n1 (h : ℤ) : om a b c ^ h * Z a b c ∉ D := fun h' => by
  have := (T.wZ_mem (h := h) (i := 1)).1 (by rwa [zpow_one])
  have h1 := Int.le_of_dvd one_pos this.1
  have := T.t2
  omega

lemma P_ne_Q (i j h h' : ℤ) : P a b c D i h ≠ Q a b c D j h' := fun e => by
  rw [P, Q, QuotientGroup.eq, mul_inv_rev, ← zpow_neg, ← zpow_neg] at e
  have c1 : Commute (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j)) (Z a b c) :=
    (((Commute.refl _).zpow_left _).mul_left (T.wZ.zpow_left _)).mul_left ((T.wZ.zpow_left _).mul_left (T.com.zpow_left _))
  have a1 := T.a_X 1
  rw [zpow_one, zpow_one] at a1
  refine T.n1 0 ?_
  rw [zpow_zero, one_mul]
  refine T.conj_mem e ?_
  calc _ = Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j) * (a * X b c) := by simp only [mul_assoc]
    _ = (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j) * Z a b c) * a := by rw [a1]; simp only [mul_assoc]
    _ = _ := by rw [c1.eq]; simp only [mul_assoc]

lemma P_ne_R (i j h h' : ℤ) : P a b c D i h ≠ R a b c D j h' := fun e => by
  rw [P, R, QuotientGroup.eq, mul_inv_rev, ← zpow_neg, ← zpow_neg] at e
  have c1 : ∀ i h h' j : ℤ, Commute (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j)) ((X b c)⁻¹ * om a b c * Z a b c) := by
    intro i h h' j
    have cX : Commute (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j)) (X b c) :=
      ((T.com.symm.zpow_left _).mul_left (T.wX.zpow_left _)).mul_left ((T.wX.zpow_left _).mul_left ((Commute.refl _).zpow_left _))
    have cw : Commute (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j)) (om a b c) :=
      ((T.wZ.symm.zpow_left _).mul_left ((Commute.refl _).zpow_left _)).mul_left
        (((Commute.refl _).zpow_left _).mul_left (T.wX.symm.zpow_left _))
    have cZ : Commute (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j)) (Z a b c) :=
      (((Commute.refl _).zpow_left _).mul_left (T.wZ.zpow_left _)).mul_left ((T.wZ.zpow_left _).mul_left (T.com.zpow_left _))
    exact (cX.inv_right.mul_right cw).mul_right cZ
  have a1 := T.a_X 1
  have b1 := T.b_Z 1
  rw [zpow_one, zpow_one] at a1
  rw [zpow_one, zpow_neg, zpow_one, zpow_one] at b1
  have h4 : (X b c)⁻¹ * om a b c * Z a b c ∈ D := by
    refine T.conj_mem e ?_
    calc _ = Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j) * (b * (a * X b c)) := by simp only [mul_assoc]
      _ = Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j) * (b * Z a b c) * a := by rw [a1]; simp only [mul_assoc]
      _ = (Z a b c ^ (-i) * om a b c ^ (-h) * (om a b c ^ h' * X b c ^ j) * ((X b c)⁻¹ * om a b c * Z a b c)) * b * a := by
          rw [b1]; simp only [mul_assoc]
      _ = _ := by rw [(c1 i h h' j).eq]; simp only [mul_assoc]
  refine T.n1 1 ?_
  have := D.mul_mem (T.XD 1) h4
  rwa [zpow_one, mul_assoc (X b c)⁻¹, mul_inv_cancel_left, ← zpow_one (om a b c)] at this

lemma Q_ne_R (i j h h' : ℤ) : Q a b c D i h ≠ R a b c D j h' := fun e => by
  rw [Q, R, ← smul (g := a), T.aQ, T.aR] at e
  exact T.P_ne_R _ _ _ _ e

omit T in
/-- A point of a class determines its image. -/
lemma act {g x y : G} (h : (x : G ⧸ D) = y) : ((g * x : G) : G ⧸ D) = (g * y : G) := smul.2 h

/-- Every point is in one of the classes. -/
lemma cover (g : G) : ∃ i h, (g : G ⧸ D) = P a b c D i h ∨ (g : G ⧸ D) = Q a b c D i h ∨ (g : G ⧸ D) = R a b c D i h := by
  have hg : g ∈ Subgroup.closure {a, b, c} := by rw [T.H.gen]; trivial
  have step : ∀ x ∈ ({a, b, c} : Set G), ∀ g : G,
      (∃ i h, (g : G ⧸ D) = P a b c D i h ∨ (g : G ⧸ D) = Q a b c D i h ∨ (g : G ⧸ D) = R a b c D i h) →
      ∃ i h, ((x * g : G) : G ⧸ D) = P a b c D i h ∨ ((x * g : G) : G ⧸ D) = Q a b c D i h ∨
        ((x * g : G) : G ⧸ D) = R a b c D i h := by
    intro x hx g hg
    obtain ⟨i, h, hg⟩ := hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> rcases hg with hg | hg | hg <;> have h' := act (g := x) hg
    · exact ⟨i, -h, Or.inr (Or.inl (by rw [h', T.aP]; rfl))⟩
    · exact ⟨i, -h, Or.inl (by rw [h', T.aQ]; rfl)⟩
    · exact ⟨i, -h - i, Or.inr (Or.inr (h'.trans (T.aR i h)))⟩
    · exact ⟨i, i - h, Or.inl (h'.trans (T.bP i h))⟩
    · exact ⟨-i, -h, Or.inr (Or.inr (by rw [h', T.bQ]; rfl))⟩
    · exact ⟨-i, -h, Or.inr (Or.inl (by rw [h', T.bR]; rfl))⟩
    · refine ⟨-i, -h, Or.inl ?_⟩
      rw [h', ← mul_assoc, T.c_w, mul_assoc, T.c_Z, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ T.H.c_mem]; rfl
    · refine ⟨-i + u, -h, Or.inr (Or.inl ?_)⟩
      rw [h', ← mul_assoc, T.c_w, mul_assoc, ← mul_assoc x, T.c_X, mul_assoc _ x a, T.e_ca, Q, zpow_add]
      rw [show om a b x ^ (-h) * (X b x ^ (-i) * (X b x ^ u * a * r)) = om a b x ^ (-h) * (X b x ^ (-i) * X b x ^ u * a) * r by
        simp only [mul_assoc], QuotientGroup.mk_mul_of_mem _ T.rD]
    · refine ⟨-i + (1 - u), -h, Or.inr (Or.inr ?_)⟩
      rw [h', ← mul_assoc, T.c_w, mul_assoc, ← mul_assoc x, T.c_X, mul_assoc _ x, ← mul_assoc x b a, T.e_cba, R, zpow_add]
      rw [show om a b x ^ (-h) * (X b x ^ (-i) * (X b x ^ (1 - u) * (b * a) * r)) =
        om a b x ^ (-h) * (X b x ^ (-i) * X b x ^ (1 - u) * (b * a)) * r by
        simp only [mul_assoc], QuotientGroup.mk_mul_of_mem _ T.rD]
  refine Subgroup.closure_induction_left (p := fun (g : G) _ => ∃ i h, (g : G ⧸ D) = P a b c D i h ∨
    (g : G ⧸ D) = Q a b c D i h ∨ (g : G ⧸ D) = R a b c D i h) ⟨0, 0, Or.inl (by rw [P, zpow_zero, zpow_zero, one_mul])⟩
    (fun x hx y _ h => step x hx y h)
    (fun x hx y _ h => ?_) hg
  have : x⁻¹ = x := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    exacts [inv_eq_of_mul_eq_one_left T.H.a2, inv_eq_of_mul_eq_one_left T.H.b2, inv_eq_of_mul_eq_one_left T.H.c2]
  rw [this]; exact step x hx y h

end Tor
end ReflAbelW
