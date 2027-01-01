import ThreeEven.CaseTwo

/-! The groups in which some hexagon away from `D` has two neighbours of `D` (`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase Explode EvenOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℤ}

/-- **Powers.** If `w³ = 1`, `(wq)³ = z` and `(wq⁻¹)³ = z⁻¹`, and `w` commutes with `z`, then `(wqˣ)³ = zˣ`. -/
lemma cube_zpow {w q z : G} (w3 : w ^ 3 = 1) (h1 : (w * q) ^ 3 = z) (h2 : (w * q⁻¹) ^ 3 = z⁻¹) (hz : Commute w z)
    (x : ℤ) : (w * q ^ x) ^ 3 = z ^ x := by
  have iw : w * w = w⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← w3]; simp only [pow_succ, pow_zero, one_mul]
  obtain ⟨p, hp⟩ : ∃ p, p = w * q * w⁻¹ := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = w⁻¹ * q * w := ⟨_, rfl⟩
  have cube : ∀ y : G, (w * y) ^ 3 = (w * y * w⁻¹) * (w⁻¹ * y * w) * y := fun y => by
    have e : w⁻¹ * (w⁻¹ * y * w) = w * y * w := by
      rw [← mul_assoc, ← mul_assoc, ← iw, show w * w * (w * w) = w * (w * w * w) by simp only [mul_assoc], iw,
        inv_mul_cancel, mul_one]
    calc (w * y) ^ 3 = w * y * (w * y * w) * y := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = _ := by rw [← e]; simp only [mul_assoc]
  have cz : ∀ y : G, y = z → w * y * w⁻¹ = z := fun y h => by rw [h, hz.eq, mul_inv_cancel_right]
  have e1 : p * o * q = z := by rw [← h1, cube, hp, ho]
  have e2 : q * o * p = z := by
    have h3 : p⁻¹ * o⁻¹ * q⁻¹ = z⁻¹ := by
      rw [← h2, cube, hp, ho]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [← inv_inj, ← h3]; simp only [mul_inv_rev, mul_assoc]
  have wp : w * p * w⁻¹ = o := by
    rw [hp, ho]
    have : w * (w * q * w⁻¹) * w⁻¹ = w * w * q * (w * w)⁻¹ := by group
    rw [this, iw, inv_inv]
  have wo : w * o * w⁻¹ = q := by rw [ho]; group
  have wq : w * q * w⁻¹ = p := hp.symm
  have conj3 : ∀ x y t : G, w * (x * y * t) * w⁻¹ = (w * x * w⁻¹) * (w * y * w⁻¹) * (w * t * w⁻¹) := fun x y t => by
    group
  have conj2 : ∀ x y : G, w * (x * y) * w⁻¹ = (w * x * w⁻¹) * (w * y * w⁻¹) := fun x y => by group
  have e3 : o * q * p = z := by rw [← cz _ e1, conj3, wp, wo, wq]
  have e4 : q * p * o = z := by rw [← cz _ e3, conj3, wp, wo, wq]
  have c1 : Commute p o := by
    have h3 := e4.trans e2.symm
    rw [mul_assoc, mul_assoc] at h3
    exact mul_left_cancel h3
  have c2 : Commute o q := by
    have h3 : w * (p * o) * w⁻¹ = w * (o * p) * w⁻¹ := by rw [c1.eq]
    rwa [conj2, conj2, wp, wo] at h3
  have c3 : Commute p q := by
    have h3 : w * (o * q) * w⁻¹ = w * (q * o) * w⁻¹ := by rw [c2.eq]
    rw [conj2, conj2, wo, wq] at h3
    exact h3.symm
  rw [cube, ← e1, (c3.mul_left c2).mul_zpow, c1.mul_zpow, hp, ho, conj_zpow]
  have h3 : w⁻¹ * q ^ x * w = (w⁻¹ * q * w) ^ x := by
    have := (conj_zpow (a := w⁻¹) (b := q) (i := x)).symm
    rwa [inv_inv] at this
  rw [h3]

/-- `(ab s^g)³ = s^(2nl)`. -/
def Un (a b c : G) (n g l : ℤ) : Prop := (a * b * (c * b) ^ g) ^ 3 = (c * b) ^ (2 * n * l)

lemma w3 (H : Pts a b c D) : (a * b) ^ 3 = 1 := by
  calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = a * b * a * (a * b * a) := by rw [H.braid]
    _ = 1 := by simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b, H.b2]

lemma rr (H : Pts a b c D) : (c * b) ^ n * b * ((c * b) ^ n * b) = 1 := by
  rw [mul_assoc, ← mul_assoc b, bs H, H.bb, ← zpow_add, add_neg_cancel, zpow_zero]

section
variable (H : Pts a b c D) (R : Ref a b c D n) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H R

/-- The reflection moves past `a`. -/
lemma ra : (c * b) ^ n * b * a = a * b * (c * b) ^ n := by
  have h := R.cen
  calc (c * b) ^ n * b * a = a * (a * ((c * b) ^ n * b) * a) := by
        simp only [← mul_assoc, H.a2, one_mul]
    _ = _ := by rw [h, mul_assoc]

lemma br : b * ((c * b) ^ n * b) = (c * b) ^ (-n) := by
  rw [← mul_assoc, bs H, H.bb]

/-- If `a s^x a = s^y a s^z b`, then `y + z ≡ n` modulo `2n`. -/
lemma line_sum {x y z : ℤ} (h : a * (c * b) ^ x * a = (c * b) ^ y * a * (c * b) ^ z * b) : 2 * n ∣ y + z - n := by
  have e1 : a * (c * b) ^ (-x) * a = (c * b) ^ (-y) * a * (c * b) ^ (-z) * b := by
    have h1 : (c * b) ^ n * b * (a * (c * b) ^ x * a) * ((c * b) ^ n * b) = a * (c * b) ^ (-x) * a := by
      calc _ = (c * b) ^ n * b * a * (c * b) ^ x * (a * ((c * b) ^ n * b) * a) * a := by
            simp only [mul_assoc, H.a2, mul_one]
        _ = a * (b * ((c * b) ^ n * (c * b) ^ x)) * (b * (c * b) ^ n) * a := by
            rw [ra H R, R.cen]; simp only [mul_assoc]
        _ = _ := by
            rw [← zpow_add, bs H, mul_assoc a, mul_assoc _ b, ← mul_assoc b b, H.b2, one_mul, ← zpow_add]
            congr 3; ring
    have h2 : (c * b) ^ n * b * ((c * b) ^ y * a * (c * b) ^ z * b) * ((c * b) ^ n * b) =
        (c * b) ^ (-y) * a * (c * b) ^ (-z) * b := by
      calc _ = (c * b) ^ n * (b * (c * b) ^ y) * a * (c * b) ^ z * (b * ((c * b) ^ n * b)) := by
            simp only [mul_assoc]
        _ = (c * b) ^ (-y) * ((c * b) ^ n * b * a) * ((c * b) ^ z * (c * b) ^ (-n)) := by
            have h3 : (c * b) ^ n * (c * b) ^ (-y) = (c * b) ^ (-y) * (c * b) ^ n := by
              rw [← zpow_add, ← zpow_add, add_comm]
            rw [br H R, bs H, ← mul_assoc, h3]; simp only [mul_assoc]
        _ = (c * b) ^ (-y) * a * (b * ((c * b) ^ n * (c * b) ^ z * (c * b) ^ (-n))) := by
            rw [ra H R]; simp only [mul_assoc]
        _ = _ := by
            rw [← zpow_add, ← zpow_add, show n + z + -n = z by ring, bs H]; simp only [mul_assoc]
    rw [← h1, h, h2]
  have e2 : a * (c * b) ^ (-x) * a = (c * b) ^ (z - n) * a * (c * b) ^ (y - n) * b := by
    have h1 : a * (c * b) ^ (-x) * a = (a * (c * b) ^ x * a)⁻¹ := by
      simp only [mul_inv_rev, ia H, zpow_neg, mul_assoc]
    rw [h1, h]
    calc ((c * b) ^ y * a * (c * b) ^ z * b)⁻¹ = b * (c * b) ^ (-z) * a * (c * b) ^ (-y) := by
          simp only [mul_inv_rev, ia H, ib H, zpow_neg, mul_assoc]
      _ = (c * b) ^ z * (b * a) * (c * b) ^ (-y) := by rw [bs H, neg_neg]; simp only [mul_assoc]
      _ = (c * b) ^ z * (c * b) ^ (-n) * a * (c * b) ^ (-n) * (b * (c * b) ^ (-y)) := by
          rw [ba H R]; simp only [mul_assoc]
      _ = (c * b) ^ z * (c * b) ^ (-n) * a * ((c * b) ^ (-n) * (c * b) ^ y) * b := by
          rw [bs H, neg_neg]; simp only [mul_assoc]
      _ = _ := by rw [← zpow_add, ← zpow_add]; congr 3; ring
  rw [e2] at e1
  have e3 := mul_right_cancel e1
  have e4 : a * (c * b) ^ (y + z - n) * a = (c * b) ^ (n - z - y) := by
    have h1 : (c * b) ^ (-(z - n)) * ((c * b) ^ (z - n) * a * (c * b) ^ (y - n)) * ((c * b) ^ z * a) =
        (c * b) ^ (-(z - n)) * ((c * b) ^ (-y) * a * (c * b) ^ (-z)) * ((c * b) ^ z * a) := by rw [e3]
    have h2 : (c * b) ^ (-(z - n)) * ((c * b) ^ (z - n) * a * (c * b) ^ (y - n)) * ((c * b) ^ z * a) =
        a * (c * b) ^ (y + z - n) * a := by
      rw [show y + z - n = (y - n) + z by ring, zpow_add, zpow_neg]; simp only [mul_assoc, inv_mul_cancel_left]
    have h3 : (c * b) ^ (-(z - n)) * ((c * b) ^ (-y) * a * (c * b) ^ (-z)) * ((c * b) ^ z * a) =
        (c * b) ^ (n - z - y) := by
      rw [show n - z - y = -(z - n) + -y by ring, zpow_add, zpow_neg _ z]
      simp only [mul_assoc, inv_mul_cancel_left, H.a2, mul_one]
    rw [← h2, h1, h3]
  exact (R.rot _).1 (e4 ▸ s_mem H _)

include xa xb xc in
/-- The hexagon `a s^j ⟨a,b⟩` has two neighbours of `D`. -/
lemma line_of {p j : ℤ} (h : a * (c * b) ^ p * a * (c * b) ^ j * a ∈ D) :
    2 * n ∣ p + j ∧ ∃ l : ℤ, a * (c * b) ^ j * a = (c * b) ^ (j + 2 * n * l) * a * (c * b) ^ (n - j) * b := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, a * (c * b) ^ p * a * (c * b) ^ j * a = (c * b) ^ e * b := by
    obtain ⟨e, h1 | h1⟩ := D_form H h
    · have h2 := congrArg χ h1
      simp [xa, xb, xc] at h2
    · exact ⟨e + 1, by rw [h1, sc H, add_sub_cancel_right]⟩
  have h1 : a * (c * b) ^ j * a = (c * b) ^ (-p) * a * (c * b) ^ e * b := by
    rw [mul_assoc _ _ b, ← he, zpow_neg]
    have h2 : ∀ x y : G, x⁻¹ * a * (a * x * a * y * a) = a * y * a := fun x y => by
      simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, inv_mul_cancel_left]
    rw [h2]
  have h2 : a * (c * b) ^ (e - n) * a = (c * b) ^ p * a * (c * b) ^ (j - n) * b := by
    have h3 : (c * b) ^ p * a * (c * b) ^ j = a * (c * b) ^ (e - n) * a * (c * b) ^ (-n) * b := by
      have h4 : (c * b) ^ p * (a * (c * b) ^ j * a) * a = (c * b) ^ p * ((c * b) ^ (-p) * a * (c * b) ^ e * b) * a := by
        rw [h1]
      have h5 : (c * b) ^ p * (a * (c * b) ^ j * a) * a = (c * b) ^ p * a * (c * b) ^ j := by
        simp only [mul_assoc, H.a2, mul_one]
      have h6 : (c * b) ^ p * ((c * b) ^ (-p) * a * (c * b) ^ e * b) * a = a * (c * b) ^ e * (b * a) := by
        rw [zpow_neg]; simp only [mul_assoc, mul_inv_cancel_left]
      rw [← h5, h4, h6, ba H R, sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
    have h4 : (c * b) ^ p * a * (c * b) ^ (j - n) * b = (c * b) ^ p * a * (c * b) ^ j * (b * (c * b) ^ n) := by
      rw [bs H, sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
    rw [h4, h3, mul_assoc _ b, ← mul_assoc b b, H.b2, one_mul, mul_assoc _ ((c * b) ^ (-n)), ← zpow_add,
      neg_add_cancel, zpow_zero, mul_one]
  have h3 := line_sum H R h1
  have h4 := line_sum H R h2
  have h5 : 2 * n ∣ p + j := by
    have := dvd_add h4 (dvd_refl (2 * n))
    rwa [show p + (j - n) - n + 2 * n = p + j by ring] at this
  refine ⟨h5, ?_⟩
  obtain ⟨α, hα⟩ := h5
  obtain ⟨β, hβ⟩ := h3
  refine ⟨-(2 * α + β), ?_⟩
  have h6 : e = n - j + 2 * n * (α + β) := by linear_combination hα + hβ
  have h7 : a * (c * b) ^ (2 * n * (α + β)) = (c * b) ^ (-(2 * n * (α + β))) * a := as H R (Dvd.intro _ rfl)
  rw [h1, h6, add_comm (n - j), zpow_add, ← mul_assoc, mul_assoc _ a, h7, ← mul_assoc, ← zpow_add]
  congr 4; linear_combination -hα

lemma Un.neg {g l : ℤ} (h : Un a b c n g l) : Un a b c n (-g) (-l) := by
  have ir : ((c * b) ^ n * b)⁻¹ = (c * b) ^ n * b := inv_eq_of_mul_eq_one_left (rr H)
  have hs : ∀ j : ℤ, (c * b) ^ n * b * (c * b) ^ j * ((c * b) ^ n * b)⁻¹ = (c * b) ^ (-j) := fun j => by
    have e : (c * b) ^ n * (c * b) ^ (-j) = (c * b) ^ (-j) * (c * b) ^ n := by rw [← zpow_add, ← zpow_add, add_comm]
    calc _ = (c * b) ^ n * (b * (c * b) ^ j) * ((c * b) ^ n * b) := by rw [ir]; simp only [mul_assoc]
      _ = (c * b) ^ n * (c * b) ^ (-j) * (b * ((c * b) ^ n * b)) := by rw [bs H]; simp only [mul_assoc]
      _ = (c * b) ^ (-j) * ((c * b) ^ n * b * ((c * b) ^ n * b)) := by rw [e]; simp only [mul_assoc]
      _ = _ := by rw [rr H, mul_one]
  have hw : (c * b) ^ n * b * (a * b) * ((c * b) ^ n * b)⁻¹ = a * b := by
    calc _ = (c * b) ^ n * b * a * (b * ((c * b) ^ n * b)) := by rw [ir]; simp only [mul_assoc]
      _ = _ := by rw [ra H R, br H R, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have h1 := congrArg (fun x => (c * b) ^ n * b * x * ((c * b) ^ n * b)⁻¹) h
  beta_reduce at h1
  rw [hs, ← conj_pow] at h1
  have h2 : (c * b) ^ n * b * (a * b * (c * b) ^ g) * ((c * b) ^ n * b)⁻¹ = a * b * (c * b) ^ (-g) := by
    rw [← hs g]; nth_rewrite 2 [← hw]; group
  rw [h2] at h1
  rw [Un, h1]; congr 1; ring

include xa xb xc in
lemma Un.comb {g l : ℤ} (h : Un a b c n g l) (x y : ℤ) : Un a b c n (x * g + 2 * n * y) (l * x + 3 * y) := by
  have h1 := h.neg H R
  rw [Un, zpow_neg, mul_neg, zpow_neg] at h1
  have hz : ∀ j : ℤ, Commute (a * b) ((c * b) ^ (2 * n * j)) := fun j => by
    have h2 := zx H R xa xb xc (a * b) (2 * n * j) (Dvd.intro j rfl)
    rwa [map_mul, xa, xb, show (((-1 * -1 : ℤˣ) : ℤˣ) : ℤ) * (2 * n * j) = 2 * n * j by simp] at h2
  have h2 := cube_zpow (w3 H) h h1 (hz l) x
  have h3 : Commute (a * b * ((c * b) ^ g) ^ x) ((c * b) ^ (2 * n * y)) :=
    (hz y).mul_left (by rw [← zpow_mul]; exact Commute.zpow_zpow_self _ _ _)
  rw [Un, zpow_add, mul_comm x g, zpow_mul, ← mul_assoc, h3.mul_pow, h2, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1; push_cast; ring

/-- The same hexagon, from the power. -/
lemma Un.line {g l : ℤ} (h : Un a b c n g l) :
    a * (c * b) ^ (n - g) * a = (c * b) ^ (-n - g + 2 * n * l) * a * (c * b) ^ g * b := by
  have h1 := h.neg H R
  rw [Un] at h1
  have e0 : a * b * a = (c * b) ^ n * a * (c * b) ^ n * a * a := by
    have h2 := asa H R
    rw [mul_assoc ((c * b) ^ n) a, mul_assoc ((c * b) ^ n), h2, ← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel,
      zpow_zero, one_mul]
  have iw : (a * b)⁻¹ = b * a := by rw [mul_inv_rev, ia H, ib H]
  have e1 : a * b * (c * b) ^ (-g) * (a * b) = (c * b) ^ (-(2 * n * l)) * ((c * b) ^ g * (b * a) * (c * b) ^ g) := by
    have hz : (a * b * (c * b) ^ (-g)) * (a * b * (c * b) ^ (-g)) * (a * b * (c * b) ^ (-g)) = (c * b) ^ (2 * n * -l) := by
      rw [← h1]; simp only [pow_succ, pow_zero, one_mul]
    have h3 : a * b * (c * b) ^ (-g) * (a * b) = (a * b * (c * b) ^ (-g)) * (a * b * (c * b) ^ (-g)) *
        (a * b * (c * b) ^ (-g)) * ((c * b) ^ g * (b * a) * (c * b) ^ g) := by
      rw [← iw, zpow_neg]; group
    rw [h3, hz, show 2 * n * -l = -(2 * n * l) by ring]
  have e2 : a * b * a * (c * b) ^ (-g) * a = (c * b) ^ (2 * n * l - g) * a * (c * b) ^ g * b := by
    have h3 : a * b * a * (c * b) ^ (-g) * a = b * (a * b * (c * b) ^ (-g) * (a * b)) * b := by
      have h4 := H.braid
      calc _ = b * a * b * (c * b) ^ (-g) * a := by rw [h4]
        _ = _ := by simp only [mul_assoc, H.b2, mul_one]
    rw [h3, e1]
    calc b * ((c * b) ^ (-(2 * n * l)) * ((c * b) ^ g * (b * a) * (c * b) ^ g)) * b =
          b * ((c * b) ^ (-(2 * n * l)) * (c * b) ^ g) * (b * a) * (c * b) ^ g * b := by simp only [mul_assoc]
      _ = _ := by
        rw [← zpow_add, bs H, mul_assoc _ b (b * a), ← mul_assoc b b, H.b2, one_mul]; congr 4; ring
  have e3 : a * (c * b) ^ (n - g) * a = (c * b) ^ (-n) * (a * b * a * (c * b) ^ (-g) * a) := by
    rw [e0, sub_eq_add_neg, zpow_add, zpow_neg (c * b) n]
    simp only [mul_assoc, H.a2, one_mul, inv_mul_cancel_left]
  rw [e3, e2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add]; congr 4; ring

/-- The power, from the hexagon. -/
lemma un_of_line {g l : ℤ} (h : a * (c * b) ^ (n - g) * a = (c * b) ^ (-n - g + 2 * n * l) * a * (c * b) ^ g * b) :
    Un a b c n g l := by
  have e0 : a * b * a = (c * b) ^ n * a * (c * b) ^ n * a * a := by
    have h2 := asa H R
    rw [mul_assoc ((c * b) ^ n) a, mul_assoc ((c * b) ^ n), h2, ← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel,
      zpow_zero, one_mul]
  have e3 : a * (c * b) ^ (n - g) * a = (c * b) ^ (-n) * (a * b * a * (c * b) ^ (-g) * a) := by
    rw [e0, sub_eq_add_neg, zpow_add, zpow_neg (c * b) n]
    simp only [mul_assoc, H.a2, one_mul, inv_mul_cancel_left]
  have e2 : a * b * a * (c * b) ^ (-g) * a = (c * b) ^ (2 * n * l - g) * a * (c * b) ^ g * b := by
    have h1 : a * b * a * (c * b) ^ (-g) * a = (c * b) ^ n * (a * (c * b) ^ (n - g) * a) := by
      rw [e3, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    rw [h1, h, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add]; congr 4; ring
  have e1 : a * b * (c * b) ^ (-g) * (a * b) = (c * b) ^ (-(2 * n * l) + g) * (b * a) * (c * b) ^ g := by
    have h4 := H.braid
    have h3 : a * b * (c * b) ^ (-g) * (a * b) = b * (a * b * a * (c * b) ^ (-g) * a) * b := by
      calc _ = b * (b * a * b * (c * b) ^ (-g) * a) * b := by
            simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul]
        _ = _ := by rw [h4]
    rw [h3, e2]
    calc b * ((c * b) ^ (2 * n * l - g) * a * (c * b) ^ g * b) * b = b * (c * b) ^ (2 * n * l - g) * a * (c * b) ^ g := by
          simp only [mul_assoc, H.b2, mul_one]
      _ = _ := by rw [bs H]; simp only [mul_assoc]; congr 2; ring
  have h5 : Un a b c n (-g) (-l) := by
    have iw : a * b * (b * a) = 1 := by simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul, H.a2]
    have h6 : (a * b * (c * b) ^ (-g)) ^ 3 = (a * b * (c * b) ^ (-g) * (a * b)) * (c * b) ^ (-g) * (a * b) * (c * b) ^ (-g) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have iw' : b * a * (a * b) = 1 := by simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, H.b2]
    rw [Un, h6, e1, mul_assoc _ ((c * b) ^ g), ← zpow_add, add_neg_cancel, zpow_zero, mul_one, mul_assoc _ (b * a), iw',
      mul_one, ← zpow_add]
    congr 1; ring
  have h6 := h5.neg H R
  rwa [neg_neg, neg_neg] at h6

lemma not_un (l : ℤ) : ¬ Un a b c n n l := fun h => by
  have h1 := h.line H R
  rw [sub_self, zpow_zero, mul_one, H.a2, mul_assoc] at h1
  refine H.a_notMem ?_
  have h2 : (c * b) ^ (-n - n + 2 * n * l) * a ∈ D := by
    rw [← D.mul_mem_cancel_right (D.mul_mem (s_mem H n) H.b_mem), ← h1]; exact D.one_mem
  exact (D.mul_mem_cancel_left (s_mem H _)).1 h2

include xa xb xc

/-- **The special family.** The powers `g` with `(ab s^g)³` in `⟨s²ⁿ⟩` are the multiples of a divisor `d` of `2n`, and
`2n/d ≥ 3` is odd. -/
theorem special_data (hS : Special a b c D n) :
    ∃ d l w : ℤ, 0 < d ∧ 1 ≤ w ∧ 2 * n = (2 * w + 1) * d ∧ Un a b c n d l := by
  have hn := R.pos
  obtain ⟨p, j, hp, h⟩ := hS
  obtain ⟨h1, l, h2⟩ := line_of H R xa xb xc h
  have hU : Un a b c n (n - j) (l + 1) := un_of_line H R (by
    rw [sub_sub_cancel, h2]; congr 4; ring)
  have hg : ¬ n ∣ n - j := fun h3 => hp (by
    have h4 := dvd_add ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h1) (dvd_sub h3 (dvd_refl n))
    rwa [show p + j + (n - j - n) = p by ring] at h4)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (Int.gcd (n - j) (2 * n) : ℤ) := ⟨_, rfl⟩
  have d0 : 0 < d := by
    rw [hd]; exact_mod_cast Int.gcd_pos_of_ne_zero_right (n - j) (by omega : 2 * n ≠ 0)
  have d1 : d ∣ n - j := by rw [hd]; exact Int.gcd_dvd_left ..
  have d2 : d ∣ 2 * n := by rw [hd]; exact Int.gcd_dvd_right ..
  have hbz := Int.gcd_eq_gcd_ab (n - j) (2 * n)
  rw [← hd] at hbz
  have hUd := hU.comb H R xa xb xc (Int.gcdA (n - j) (2 * n)) (Int.gcdB (n - j) (2 * n))
  rw [mul_comm _ (n - j), ← hbz] at hUd
  have hnd : ¬ n ∣ d := fun h3 => hg (h3.trans d1)
  obtain ⟨u, hu⟩ := d2
  rcases Int.even_or_odd' u with ⟨w, rfl | rfl⟩
  · exfalso
    have h3 := hUd.comb H R xa xb xc w 0
    have h4 : w * d + 2 * n * 0 = n := by
      have : 2 * (w * d) = 2 * n := by rw [hu]; ring
      omega
    rw [h4] at h3
    exact not_un H R _ h3
  · refine ⟨d, _, w, d0, ?_, by rw [hu]; ring, hUd⟩
    by_contra hw
    rcases lt_or_eq_of_le (by omega : w ≤ 0) with h3 | h3
    · have : d * (2 * w + 1) ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) d0.le
      omega
    · rw [h3] at hu
      exact hnd ⟨2, by linear_combination -hu⟩

/-- The third point of the hexagon is not at `D` or at a neighbour of `D`. -/
lemma far {d w t : ℤ} (hu : 2 * n = (2 * w + 1) * d) (ht : ¬ 2 * n ∣ t * d) (q : ℤ) :
    ((1 : G) : G ⧸ D) ∉ tri a b D (a * (c * b) ^ (n - t * d) * b * a * (c * b) ^ q) := fun h => by
  have key : ∀ q : ℤ, a * (c * b) ^ (n - t * d) * b * a * (c * b) ^ q * a ∉ D := fun q h => by
    have e : a * (c * b) ^ (n - t * d) * b * a * (c * b) ^ q * a =
        a * (c * b) ^ (-(t * d)) * a * (c * b) ^ (-n - q - n) * a * ((c * b) ^ (-n) * b) := by
      calc _ = a * (c * b) ^ (n - t * d) * (b * a) * (c * b) ^ q * a := by simp only [mul_assoc]
        _ = a * ((c * b) ^ (n - t * d) * (c * b) ^ (-n)) * a * (c * b) ^ (-n) * (b * (c * b) ^ q) * a := by
            rw [ba H R]; simp only [mul_assoc]
        _ = a * (c * b) ^ (-(t * d)) * a * ((c * b) ^ (-n) * (c * b) ^ (-q)) * (b * a) := by
            rw [← zpow_add, bs H]; simp only [mul_assoc]; congr 3; ring
        _ = a * (c * b) ^ (-(t * d)) * a * ((c * b) ^ (-n + -q) * (c * b) ^ (-n)) * a * ((c * b) ^ (-n) * b) := by
            rw [← zpow_add, ba H R]; simp only [mul_assoc]
        _ = _ := by rw [← zpow_add]; ring_nf
    rw [e, D.mul_mem_cancel_right (D.mul_mem (s_mem H _) H.b_mem)] at h
    obtain ⟨h1, l', h2⟩ := line_of H R xa xb xc h
    obtain ⟨m, hm⟩ := h1
    have hU' : Un a b c n (n - (-n - q - n)) (l' + 1) := un_of_line H R (by
      rw [sub_sub_cancel, h2]; congr 4; ring)
    have h3 := hU'.comb H R xa xb xc (2 * w + 1) ((2 * w + 1) * m + t - w)
    have h4 : (2 * w + 1) * (n - (-n - q - n)) + 2 * n * ((2 * w + 1) * m + t - w) = n := by
      linear_combination (-(2 * w + 1)) * hm + t * hu
    rw [h4] at h3
    exact not_un H R _ h3
  rcases (one_mem_tri H).1 h with h | h | h
  · rw [D.mul_mem_cancel_right (s_mem H q)] at h
    have h1 : a * ((c * b) ^ (n - t * d) * b) * a ∈ D := by simpa only [mul_assoc] using h
    rw [R.ref, sub_sub_cancel_left, dvd_neg] at h1
    exact ht h1
  · exact key q h
  · rw [ba' H R, mul_assoc _ ((c * b) ^ q), ← zpow_add, mul_assoc _ _ b,
      D.mul_mem_cancel_right (D.mul_mem (s_mem H _) H.b_mem)] at h
    exact key _ h

end

end ThreeEven
