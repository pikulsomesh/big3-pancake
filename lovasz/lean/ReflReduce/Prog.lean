import ReflAbel.Alg2

/-! Solutions in arithmetic progression: when `X` commutes with `aXa`, and when `(Xba)³ = 1`. -/

namespace ReflReduce

open ReflAbel

universe u
variable {G : Type u} [Group G]

/-- If `h³ = (yh)³ = (y²h)³ = 1`, then `y` commutes with `h⁻¹yh`. -/
lemma three {y h : G} (h0 : h ^ 3 = 1) (h1 : (y * h) ^ 3 = 1) (h2 : (y ^ 2 * h) ^ 3 = 1) : Commute y (h⁻¹ * y * h) := by
  have hi : h⁻¹ = h * h := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← pow_succ]; exact h0)
  have cube : ∀ x : G, (x * h) ^ 3 = x * (h * x * h⁻¹) * (h⁻¹ * x * h) := fun x => by
    have e : h⁻¹ * h⁻¹ = h := by rw [← mul_inv_rev, ← hi, inv_inv]
    calc (x * h) ^ 3 = x * h * x * h * x * h := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = x * h * x * (h⁻¹ * h⁻¹) * x * h := by rw [e]
      _ = _ := by simp only [mul_assoc]
  rw [cube] at h1 h2
  have e1 : h * y ^ 2 * h⁻¹ = (h * y * h⁻¹) ^ 2 := by rw [pow_two, pow_two]; group
  have e2 : h⁻¹ * y ^ 2 * h = (h⁻¹ * y * h) ^ 2 := by rw [pow_two, pow_two]; group
  rw [e1, e2] at h2
  generalize h * y * h⁻¹ = y1 at h1 h2
  generalize h⁻¹ * y * h = y2 at h1 h2 ⊢
  have e3 : y1 = y⁻¹ * y2⁻¹ := by
    rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc]
    have := congrArg (fun z => y⁻¹ * z * y) h1
    simpa [mul_assoc] using this
  have h3 : y * y2⁻¹ * y⁻¹ * y2 = 1 := by
    rw [← h2, e3, pow_two, pow_two, pow_two]; group
  have h4 : y * y2⁻¹ = y2⁻¹ * y := by
    have := congrArg (fun z => z * y2⁻¹ * y) h3
    simpa [mul_assoc] using this
  exact (Commute.inv_right_iff (a := y) (b := y2)).1 h4

/-- **Three solutions in progression give a commuting power.** -/
theorem com_of_three {a b c : G} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1) {e d : ℤ}
    (h0 : ((c * b) ^ e * (b * a)) ^ 3 = 1) (h1 : ((c * b) ^ (e + d) * (b * a)) ^ 3 = 1)
    (h2 : ((c * b) ^ (e + 2 * d) * (b * a)) ^ 3 = 1) : Commute ((c * b) ^ d) (a * (c * b) ^ d * a) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  have bs : ∀ i : ℤ, b * (c * b) ^ i * b = ((c * b) ^ i)⁻¹ := fun i => by
    have h : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by rw [ib, mul_inv_rev, ib, ic, mul_assoc, mul_assoc c, b2, mul_one]
    have := conj_zpow (i := i) (a := b) (b := c * b)
    rw [h, ib] at this
    rw [← this, inv_zpow]
  have h3 := three (y := (c * b) ^ d) h0 (by rw [← mul_assoc, ← zpow_add, add_comm]; exact h1)
    (by rw [← mul_assoc, pow_two, ← zpow_add, ← zpow_add, show d + d + e = e + 2 * d by ring]; exact h2)
  have e1 : ((c * b) ^ e * (b * a))⁻¹ * (c * b) ^ d * ((c * b) ^ e * (b * a)) = (a * (c * b) ^ d * a)⁻¹ := by
    calc _ = a * (b * ((c * b) ^ (-e) * (c * b) ^ d * (c * b) ^ e) * b) * a := by
          rw [mul_inv_rev, mul_inv_rev, ia, ib, ← zpow_neg]; simp only [mul_assoc]
      _ = a * (b * (c * b) ^ d * b) * a := by rw [← zpow_add, ← zpow_add, show -e + d + e = d by ring]
      _ = _ := by rw [bs, mul_inv_rev, mul_inv_rev, ia, mul_assoc]
  rw [e1] at h3
  exact Commute.inv_right_iff.1 h3

section
variable {a b c r : G} {k : ℤ} {d : ℕ} (C : Com a b c r k d)
include C

/-- `(s^d ba)³ = 1` means `s^(-k) Z s^k = X Z⁻¹`. -/
lemma om_iff : ((c * b) ^ d * (b * a)) ^ 3 = 1 ↔
    (c * b) ^ (-k) * (a * (c * b) ^ d * a) * (c * b) ^ k = (c * b) ^ d * (a * (c * b) ^ d * a)⁻¹ := by
  have hb3 : (b * a) ^ 3 = 1 := by
    have h := C.braid
    have : (b * a) ^ 3 = b * a * b * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, h, show b * a * b * (b * a * b) = b * a * (b * b) * a * b by simp only [mul_assoc], C.b2, mul_one, mul_assoc b, C.a2,
      mul_one, C.b2]
  have k1 := C.conj1 0
  have k2 := C.conj2 0
  rw [zpow_zero, one_mul, zero_sub, neg_neg] at k1
  rw [zpow_zero, one_mul] at k2
  rw [C.cube hb3, k1, k2]
  have hc := C.com
  generalize (c * b) ^ d = X at hc ⊢
  generalize a * X * a = Z at hc ⊢
  rw [zpow_neg]
  generalize (c * b) ^ k = w
  have e : w⁻¹ * Z⁻¹ * w = (w⁻¹ * Z * w)⁻¹ := by group
  rw [e]
  generalize w⁻¹ * Z * w = Y
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  constructor
  · intro h; rw [← hc.inv_right.eq.symm, h, inv_mul_cancel_left]
  · intro h; rw [h, hc.inv_right.eq, mul_inv_cancel_left]

/-- **The cube of `s^d ba`.** Let `s^d` commute with `Z = a s^d a` and let `e`, `e + d` be solutions. Then `d` is a solution
exactly when `s^e` commutes with `Z`. -/
theorem cube_iff {e : ℤ} (h0 : ((c * b) ^ e * (b * a)) ^ 3 = 1) (h1 : ((c * b) ^ (e + d) * (b * a)) ^ 3 = 1) :
    ((c * b) ^ d * (b * a)) ^ 3 = 1 ↔ Commute ((c * b) ^ e) (a * (c * b) ^ d * a) := by
  have h2 := C.diff h0 h1
  rw [om_iff C, ← h2]
  generalize a * (c * b) ^ d * a = Z
  have e1 : (c * b) ^ (e - k) * Z * (c * b) ^ (-(e - k)) = (c * b) ^ (-k) * ((c * b) ^ e * Z * ((c * b) ^ e)⁻¹) * (c * b) ^ k := by
    rw [show e - k = -k + e by ring, neg_add_rev, neg_neg, zpow_add, zpow_add, zpow_neg _ e]; simp only [mul_assoc]
  rw [e1]
  constructor
  · intro h
    have h3 := mul_left_cancel (mul_right_cancel h)
    exact (mul_inv_eq_iff_eq_mul.1 h3.symm)
  · intro h
    rw [mul_inv_eq_iff_eq_mul.2 h.eq]

/-- **A sufficient condition**: `e` is a combination of `2(e - k)` and `d`. -/
theorem cube_of_comb {e u v : ℤ} (h0 : ((c * b) ^ e * (b * a)) ^ 3 = 1) (h1 : ((c * b) ^ (e + d) * (b * a)) ^ 3 = 1)
    (he : e = 2 * (e - k) * u + d * v) : ((c * b) ^ d * (b * a)) ^ 3 = 1 := by
  rw [cube_iff C h0 h1]
  have h2 := C.diff h0 h1
  have hc := C.com
  have hX : Commute ((c * b) ^ (e - k)) ((c * b) ^ d) := ((Commute.refl (c * b)).zpow_left _).pow_right d
  have cf : Commute ((c * b) ^ (2 * (e - k))) (a * (c * b) ^ d * a) := by
    rw [two_mul, zpow_add]
    generalize a * (c * b) ^ d * a = Z at *
    rw [zpow_neg] at h2
    generalize (c * b) ^ (e - k) = w at *
    generalize (c * b) ^ d = X at *
    refine mul_inv_eq_iff_eq_mul.1 ?_
    calc w * w * Z * (w * w)⁻¹ = w * (w * Z * w⁻¹) * w⁻¹ := by group
      _ = w * (X * Z⁻¹) * w⁻¹ := by rw [h2]
      _ = (w * X * w⁻¹) * (w * Z * w⁻¹)⁻¹ := by group
      _ = X * (X * Z⁻¹)⁻¹ := by rw [h2, mul_inv_eq_iff_eq_mul.2 hX.eq]
      _ = Z := by rw [mul_inv_rev, inv_inv, ← mul_assoc, hc.eq, mul_inv_cancel_right]
  have cd : Commute ((c * b) ^ (d : ℤ)) (a * (c * b) ^ d * a) := by rw [zpow_natCast]; exact hc
  have h3 := (cf.zpow_left u).mul_left (cd.zpow_left v)
  rwa [← zpow_mul, ← zpow_mul, ← zpow_add, ← he] at h3
end

end ReflReduce
