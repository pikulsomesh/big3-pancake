import SquareNormal.Seg

/-! Identities in the groups of the family, and the pieces that run along one line. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- The relations in a general form: `α = (b * c) ^ 2`, `s = (a * b) ^ 2`. -/
structure Rel (a b c α s : G) (j : ℤ) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  as : a * s * a⁻¹ = s⁻¹
  bs : b * s * b⁻¹ = s⁻¹
  cs : c * s * c⁻¹ = s
  bα : b * α * b⁻¹ = α⁻¹
  cα : c * α * c⁻¹ = α⁻¹
  com : Commute α s
  aα : a * α * a⁻¹ = α * s ^ j
  ab : a * b * a * b = s
  bc : b * c * b * c = α

namespace Rel
variable {a b c α s : G} {j : ℤ} (R : Rel a b c α s j)
include R

lemma ra (g : G) : a * (a * g) = g := by rw [← mul_assoc, R.aa, one_mul]
lemma rb (g : G) : b * (b * g) = g := by rw [← mul_assoc, R.bb, one_mul]
lemma rc (g : G) : c * (c * g) = g := by rw [← mul_assoc, R.cc, one_mul]
lemma ras (e : ℤ) (g : G) : a * (s ^ e * g) = s ^ (-e) * (a * g) := by
  have : a * s ^ e * a⁻¹ = s ^ (-e) := by rw [← conj_zpow, R.as, inv_zpow, zpow_neg]
  rw [← this]; group
lemma rbs (e : ℤ) (g : G) : b * (s ^ e * g) = s ^ (-e) * (b * g) := by
  have : b * s ^ e * b⁻¹ = s ^ (-e) := by rw [← conj_zpow, R.bs, inv_zpow, zpow_neg]
  rw [← this]; group
lemma rcs (e : ℤ) (g : G) : c * (s ^ e * g) = s ^ e * (c * g) := by
  have : c * s ^ e * c⁻¹ = s ^ e := by rw [← conj_zpow, R.cs]
  nth_rw 2 [← this]; group
lemma rαs (x e : ℤ) (g : G) : α ^ x * (s ^ e * g) = s ^ e * (α ^ x * g) := by
  rw [← mul_assoc, (R.com.zpow_zpow x e).eq, mul_assoc]
lemma rcα (x : ℤ) (g : G) : c * (α ^ x * g) = α ^ (-x) * (c * g) := by
  have : c * α ^ x * c⁻¹ = α ^ (-x) := by rw [← conj_zpow, R.cα, inv_zpow, zpow_neg]
  rw [← this]; group
lemma rbα (x : ℤ) (g : G) : b * (α ^ x * g) = α ^ (-x) * (b * g) := by
  have : b * α ^ x * b⁻¹ = α ^ (-x) := by rw [← conj_zpow, R.bα, inv_zpow, zpow_neg]
  rw [← this]; group
lemma raα (x : ℤ) (g : G) : a * (α ^ x * g) = s ^ (j * x) * (α ^ x * (a * g)) := by
  have : a * α ^ x * a⁻¹ = s ^ (j * x) * α ^ x := by
    rw [← conj_zpow, R.aα, (R.com.zpow_right j).mul_zpow, ← zpow_mul, (R.com.zpow_zpow x (j * x)).eq]
  rw [← mul_assoc, ← mul_assoc, ← this]; group
lemma rss (e f : ℤ) (g : G) : s ^ e * (s ^ f * g) = s ^ (e + f) * g := by rw [← mul_assoc, ← zpow_add]
lemma rαα (x y : ℤ) (g : G) : α ^ x * (α ^ y * g) = α ^ (x + y) * g := by rw [← mul_assoc, ← zpow_add]
/-- `a * b = (a * b) ^ 2 * b * a`. -/
lemma rab (g : G) : a * (b * g) = s ^ (1 : ℤ) * (b * (a * g)) := by
  rw [zpow_one, ← R.ab]; simp only [mul_assoc, R.rb, R.ra]
/-- `c * b = (b * c) ^ (-2) * b * c`. -/
lemma rcb (g : G) : c * (b * g) = α ^ (-1 : ℤ) * (b * (c * g)) := by
  have h := R.rbα 1 (c * g)
  rw [zpow_one] at h
  rw [← h, ← R.bc]; simp only [mul_assoc, R.rb, R.rc]
omit R in
lemma nf {e e' x x' : ℤ} (h : e = e') (h' : x = x') (w : G) : s ^ e * (α ^ x * w) = s ^ e' * (α ^ x' * w) := by
  rw [h, h']

lemma ext {x y : G} (h : ∀ g, x * g = y * g) : x = y := mul_right_cancel (h 1)

lemma id_a1 (x : ℤ) : a * (α ^ (-x) * (c * b)) * a = s ^ (1 + j * x) * (a * c * a * (α ^ x * (b * c)) * c) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]
  congr 2; ring

lemma id_a2 (x : ℤ) : c * a * α ^ x * a = s ^ (j * x) * (α ^ (-x) * c) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]

lemma id_a3 : c * b * c * a = s ^ (j - 1) * (a * (c * b) * c) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]
  rw [show j - 1 + (j * -1 + 1) = 0 by ring, zpow_zero, one_mul]

lemma id_a4 (x : ℤ) : a * α ^ (-x) * c * a = s ^ (j * x) * (a * c * a * α ^ x) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]
  congr 2; ring

lemma id_a5 : a * c * a * (b * c) * c * a = s ^ (-1 : ℤ) * (a * (c * b)) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]

lemma id_a7 (x : ℤ) : c * a * (α ^ x * (b * c)) * c * a = s ^ (j * x + 1) * (α ^ (-x) * (c * b)) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]


lemma id_a8 : c * b * a = s ^ (-1 : ℤ) * (c * a * (b * c) * c) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]
  rw [neg_add_cancel, zpow_zero, one_mul]

lemma id_y (x q : ℤ) : a * c * a * (α ^ x * (b * c)) = s ^ q * (a * c * (a * c) * (c * (α ^ x * (b * c)) * s ^ q)) := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]
  exact nf (by ring) (by ring) _

lemma id_yy (x q : ℤ) : c * (α ^ x * (b * c)) * s ^ q * (c * (α ^ x * (b * c)) * s ^ q) = 1 := by
  refine R.ext fun g => ?_
  simp only [mul_assoc, R.ra, R.rb, R.rc, R.ras, R.rbs, R.rcs, R.rαs, R.rcα, R.rbα, R.raα, R.rss, R.rαα, R.rab,
    R.rcb]
  rw [neg_add_cancel, show -x + -1 + -(-x + -1) = 0 by ring, zpow_zero, zpow_zero, one_mul]

lemma ca_s (r : ℕ) (e : ℤ) : (c * a) ^ r * s ^ e = s ^ ((-1) ^ r * e) * (c * a) ^ r := by
  induction r generalizing e with
  | zero => simp
  | succ r ih =>
    have h1 : c * a * s ^ e = s ^ (-e) * (c * a) := by
      refine R.ext fun g => ?_
      simp only [mul_assoc, R.ras, R.rcs]
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc]
    congr 2; ring

lemma id_a6 (r : ℕ) : (c * a) ^ (r + 1) * (b * c) * c * a = s ^ ((-1 : ℤ) ^ r) * ((c * a) ^ r * (c * b)) := by
  have h1 : c * a * (b * c) * c * a = s ^ (1 : ℤ) * (c * b) := by
    refine R.ext fun g => ?_
    simp only [mul_assoc, R.ra, R.rc, R.rcs, R.rab]
  have h2 : (c * a) ^ (r + 1) * (b * c) * c * a = (c * a) ^ r * (c * a * (b * c) * c * a) := by
    rw [pow_succ]; simp only [mul_assoc]
  rw [h2, h1, ← mul_assoc, R.ca_s, mul_one, mul_assoc]

end Rel

/-! ### Runs along a line -/

/-- The elements `u * (b * c) ^ i` with `lo ≤ i ≤ hi`. -/
def RI (b c u : G) (lo hi : ℤ) : Set G := {v | ∃ i : ℤ, lo ≤ i ∧ i ≤ hi ∧ v = u * (b * c) ^ i}
/-- The elements `u * (b * c) ^ i * c` with `lo ≤ i ≤ hi`. -/
def RC (b c u : G) (lo hi : ℤ) : Set G := {v | ∃ i : ℤ, lo ≤ i ∧ i ≤ hi ∧ v = u * (b * c) ^ i * c}

namespace Seg
variable {a b c s : G} (bb : b * b = 1) (cc : c * c = 1)
include bb cc

lemma cb_eq : c * b = (b * c)⁻¹ := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left bb, inv_eq_of_mul_eq_one_left cc]

lemma c_bc (m : ℕ) : c * (b * c) ^ m = (c * b) ^ m * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]

lemma c_cb (m : ℕ) : c * (c * b) ^ m = (b * c) ^ m * c := by
  have h := c_bc bb cc m
  have cc' : ∀ g, c * (c * g) = g := fun g => by rw [← mul_assoc, cc, one_mul]
  calc c * (c * b) ^ m = c * ((c * b) ^ m * c) * c := by rw [mul_assoc, mul_assoc, cc, mul_one]
    _ = _ := by rw [← h, cc']

lemma up1 (u : G) (p : ℤ) (m : ℕ) :
    Seg a b c s (RI b c u p (p + m - 1) ∪ RC b c u (p + 1) (p + m)) (u * (b * c) ^ p) 0 (u * (b * c) ^ (p + m))
      (2 * m) := by
  have h := alt (a := a) (b := b) (c := c) (s := s) (x := b) (y := c) (by simp) (by simp) (u * (b * c) ^ p) m
  rw [mul_assoc, ← zpow_natCast, ← zpow_add] at h
  refine h.mono ?_
  rintro v (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
  · refine ⟨(i - p).toNat, by omega, Or.inl ?_⟩
    rw [mul_assoc, ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]; congr 2; ring
  · refine ⟨(i - p - 1).toNat, by omega, Or.inr ?_⟩
    rw [mul_assoc u ((b * c) ^ p), ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega),
      show i = p + (i - p - 1) + 1 by ring, zpow_add_one, show p + (p + (i - p - 1) + 1 - p - 1) = p + (i - p - 1) by ring]
    simp only [mul_assoc, cc, mul_one]

lemma dn1 (u : G) (p : ℤ) (m : ℕ) :
    Seg a b c s (RI b c u (p - m + 1) p ∪ RC b c u (p - m + 1) p) (u * (b * c) ^ p) 0 (u * (b * c) ^ (p - m))
      (2 * m) := by
  have h := alt (a := a) (b := b) (c := c) (s := s) (x := c) (y := b) (by simp) (by simp) (u * (b * c) ^ p) m
  rw [cb_eq bb cc, mul_assoc, ← zpow_natCast, inv_zpow', ← zpow_add, ← sub_eq_add_neg] at h
  refine h.mono ?_
  rintro v (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
  · refine ⟨(p - i).toNat, by omega, Or.inl ?_⟩
    rw [mul_assoc, ← zpow_natCast, inv_zpow', ← zpow_add, Int.toNat_of_nonneg (by omega)]; congr 2; ring
  · refine ⟨(p - i).toNat, by omega, Or.inr ?_⟩
    rw [mul_assoc u ((b * c) ^ p), ← zpow_natCast, inv_zpow', ← zpow_add, Int.toNat_of_nonneg (by omega)]
    congr 3; ring

lemma up2 (u : G) (p : ℤ) (m : ℕ) :
    Seg a b c s (RC b c u p (p + m - 1) ∪ RI b c u p (p + m - 1)) (u * (b * c) ^ p * c) 0
      (u * (b * c) ^ (p + m) * c) (2 * m) := by
  have h := alt (a := a) (b := b) (c := c) (s := s) (x := c) (y := b) (by simp) (by simp) (u * (b * c) ^ p * c) m
  have e : ∀ m : ℕ, u * (b * c) ^ p * c * (c * b) ^ m = u * (b * c) ^ (p + m) * c := by
    intro m
    rw [mul_assoc, c_cb bb cc, ← mul_assoc, mul_assoc u, ← zpow_natCast, ← zpow_add]
  rw [e] at h
  refine h.mono ?_
  rintro v (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
  · refine ⟨(i - p).toNat, by omega, Or.inl ?_⟩
    rw [e, Int.toNat_of_nonneg (by omega)]; congr 3; ring
  · refine ⟨(i - p).toNat, by omega, Or.inr ?_⟩
    rw [e, Int.toNat_of_nonneg (by omega), mul_assoc _ c c, cc, mul_one]; congr 2; ring

lemma dn2 (u : G) (p : ℤ) (m : ℕ) :
    Seg a b c s (RC b c u (p - m + 1) p ∪ RI b c u (p - m) (p - 1)) (u * (b * c) ^ p * c) 0
      (u * (b * c) ^ (p - m) * c) (2 * m) := by
  have h := alt (a := a) (b := b) (c := c) (s := s) (x := b) (y := c) (by simp) (by simp) (u * (b * c) ^ p * c) m
  have e : ∀ m : ℕ, u * (b * c) ^ p * c * (b * c) ^ m = u * (b * c) ^ (p - m) * c := by
    intro m
    rw [mul_assoc, c_bc bb cc, ← mul_assoc, mul_assoc u, cb_eq bb cc, ← zpow_natCast, inv_zpow', ← zpow_add, sub_eq_add_neg]
  rw [e] at h
  refine h.mono ?_
  rintro v (⟨i, h1, h2, rfl⟩ | ⟨i, h1, h2, rfl⟩)
  · refine ⟨(p - i).toNat, by omega, Or.inl ?_⟩
    rw [e, Int.toNat_of_nonneg (by omega)]; congr 3; ring
  · refine ⟨(p - i - 1).toNat, by omega, Or.inr ?_⟩
    rw [e, Int.toNat_of_nonneg (by omega), mul_assoc _ c b, cb_eq bb cc, mul_assoc, ← zpow_sub_one]; congr 2; ring

end Seg
end SquareNormal
