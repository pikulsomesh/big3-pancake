import Dense.Defs
import Mathlib.Tactic

/-! Algebra of pure and mixed values. -/

namespace Dense

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G]

/-- The relations between `r = cb`, `w = ba`, `s = w⁻¹rw`, `u = wrw⁻¹` that are used. -/
structure Sys (a b r s u w : G) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  wab : w = b * a
  w3 : w * w * w = 1
  rw_ : ∀ n : ℤ, r ^ n * w = w * s ^ n
  sw : ∀ n : ℤ, s ^ n * w = w * u ^ n
  uw : ∀ n : ℤ, u ^ n * w = w * r ^ n
  ar : ∀ n : ℤ, a * r ^ n * a = s ^ (-n)
  as : ∀ n : ℤ, a * s ^ n * a = r ^ (-n)
  br : ∀ n : ℤ, b * r ^ n * b = r ^ (-n)
  dis : ∀ i j : ℤ, r ^ i = s ^ j → r ^ i = 1

lemma sys_of {a b c : G} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    Sys a b (c * b) ((b * a)⁻¹ * (c * b) * (b * a)) ((b * a) * (c * b) * (b * a)⁻¹) (b * a) := by
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  have w3 : (b * a) * (b * a) * (b * a) = 1 := by
    have : ((a * b) ^ 3)⁻¹ = 1 := by rw [h3, inv_one]
    simpa [pow_succ, ai, bi, mul_assoc] using this
  have cj : ∀ (g x : G) (n : ℤ), (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := fun g x n => by
    simpa using conj_zpow (a := g⁻¹) (b := x) (i := n)
  have cj' : ∀ (g x : G) (n : ℤ), (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ := fun g x n => conj_zpow
  have ww : (b * a)⁻¹ = b * a * (b * a) := inv_eq_of_mul_eq_one_left w3
  have br : ∀ n : ℤ, b * (c * b) ^ n * b = (c * b) ^ (-n) := fun n => by
    have h := cj' b (c * b) n
    rw [bi] at h
    rw [← h, zpow_neg, ← inv_zpow]
    congr 1
    simp [bi, ci, mul_assoc, b2]
  have ar : ∀ n : ℤ, a * (c * b) ^ n * a = ((b * a)⁻¹ * (c * b) * (b * a)) ^ (-n) := fun n => by
    rw [cj, ← br n]
    simp only [mul_inv_rev, ai, bi, mul_assoc]
    rw [← mul_assoc b b, b2, one_mul, ← mul_assoc b b, b2, one_mul]
  refine ⟨a2, b2, rfl, w3, fun n => ?_, fun n => ?_, fun n => ?_, ar, fun n => ?_, br,
    fun i j h => ?_⟩
  · rw [cj]; group
  · rw [cj, cj']
    rw [show b * a * (b * a * (c * b) ^ n * (b * a)⁻¹) = (b * a * (b * a)) * (c * b) ^ n * (b * a)⁻¹
      by simp only [mul_assoc], ← ww]
    nth_rw 3 [ww]
    simp only [mul_assoc]
  · rw [cj']; group
  · have h := ar (-n)
    rw [neg_neg] at h
    rw [← h]
    simp only [mul_assoc, a2, mul_one]
    rw [← mul_assoc, a2, one_mul]
  · have hr : c * b ∈ Subgroup.closure {b, c} :=
      mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    refine hF _ (zpow_mem hr _) ?_
    have h2 := ar (-j)
    rw [neg_neg] at h2
    rw [h, ← h2]
    have : a * (a * (c * b) ^ (-j) * a) * a = (c * b) ^ (-j) := by
      simp only [mul_assoc, a2, mul_one]
      rw [← mul_assoc, a2, one_mul]
    rw [this]
    exact zpow_mem hr _

namespace Sys
variable {a b r s u w : G} (H : Sys a b r s u w)
include H

lemma pure_iff (x : ℤ) : (r ^ x * w) ^ 3 = 1 ↔ r ^ x * u ^ x * s ^ x = 1 := by
  have : (r ^ x * w) ^ 3 = r ^ x * u ^ x * s ^ x := by
    calc (r ^ x * w) ^ 3 = r ^ x * (w * r ^ x) * w * (r ^ x * w) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = r ^ x * u ^ x * (w * w * w) * s ^ x := by
          rw [← H.uw, H.rw_]; simp only [mul_assoc]
      _ = _ := by rw [H.w3, mul_one]
  rw [this]

lemma mixed_iff (x y : ℤ) :
    r ^ x * w⁻¹ * (r ^ x * w) * (r ^ y * w) = 1 ↔ r ^ x * s ^ x * (r ^ y * w) = 1 := by
  rw [H.rw_ x]; simp only [mul_assoc, inv_mul_cancel_left]

/-- When `x + d` is pure, for a pure `x`. -/
lemma p1 {x : ℤ} (h : r ^ x * u ^ x * s ^ x = 1) (d : ℤ) :
    r ^ (x + d) * u ^ (x + d) * s ^ (x + d) = 1 ↔
      s ^ x * r ^ d * (s ^ x)⁻¹ = (u ^ d * s ^ d)⁻¹ := by
  have h' : r ^ x * u ^ x = (s ^ x)⁻¹ := eq_inv_of_mul_eq_one_left h
  have : r ^ (x + d) * u ^ (x + d) * s ^ (x + d) =
      (s ^ x)⁻¹ * ((s ^ x * r ^ d * (s ^ x)⁻¹) * (u ^ d * s ^ d)) * s ^ x := by
    rw [add_comm x d, zpow_add r, add_comm d x, zpow_add u, add_comm x d, zpow_add s]
    calc _ = r ^ d * (r ^ x * u ^ x) * u ^ d * s ^ d * s ^ x := by simp only [mul_assoc]
      _ = _ := by rw [h']; group
  rw [this, eq_inv_iff_mul_eq_one]
  constructor
  · intro h
    have h2 := congrArg (fun z => s ^ x * z * (s ^ x)⁻¹) h
    simpa [mul_assoc] using h2
  · intro h; rw [h]; group

/-- Two pairs of pure values with the same difference give commuting powers. -/
lemma p2 {x x' d : ℤ} (h : r ^ x * u ^ x * s ^ x = 1) (h' : r ^ x' * u ^ x' * s ^ x' = 1)
    (hd : r ^ (x + d) * u ^ (x + d) * s ^ (x + d) = 1)
    (hd' : r ^ (x' + d) * u ^ (x' + d) * s ^ (x' + d) = 1) :
    Commute (s ^ (x' - x)) (r ^ d) := by
  have h1 := ((H.p1 h d).1 hd).trans ((H.p1 h' d).1 hd').symm
  have h2 := congrArg (fun z => (s ^ x)⁻¹ * z * s ^ x') h1
  rw [sub_eq_neg_add, zpow_add, zpow_neg]
  show _ * _ = _ * _
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h2
  simp only [mul_assoc]
  exact h2.symm

lemma comm_su {t : ℤ} (h : Commute (r ^ t) (s ^ t)) : Commute (s ^ t) (u ^ t) := by
  have e1 : s ^ t = w⁻¹ * r ^ t * w := by rw [mul_assoc, H.rw_, inv_mul_cancel_left]
  have e2 : u ^ t = w⁻¹ * s ^ t * w := by rw [mul_assoc, H.sw, inv_mul_cancel_left]
  have := h.conj w⁻¹
  simp only [inv_inv] at this
  rwa [← e1, ← e2] at this

/-- Pure values `x`, `x + t` with a commuting `t` give a whole coset. -/
lemma coset {t x : ℤ} (C : Commute (r ^ t) (s ^ t)) (h : r ^ x * u ^ x * s ^ x = 1)
    (ht : r ^ (x + t) * u ^ (x + t) * s ^ (x + t) = 1) (j : ℤ) :
    r ^ (x + t * j) * u ^ (x + t * j) * s ^ (x + t * j) = 1 := by
  rw [H.p1 h]
  have h1 := (H.p1 h t).1 ht
  have h2 := congrArg (· ^ j) h1
  simp only [conj_zpow, ← zpow_mul] at h2
  rw [h2, inv_zpow, (H.comm_su C).symm.mul_zpow, ← zpow_mul, ← zpow_mul]

/-- Two mixed values and their third turns. -/
lemma m1 {x d y y' : ℤ} (h : r ^ x * s ^ x * (r ^ y * w) = 1)
    (h' : r ^ (x + d) * s ^ (x + d) * (r ^ y' * w) = 1) :
    r ^ d * s ^ d = s ^ x * r ^ (y - y') * (s ^ x)⁻¹ := by
  have h1 := h'.trans h.symm
  rw [zpow_add r, add_comm x d, zpow_add s] at h1
  simp only [← mul_assoc, mul_left_inj] at h1
  simp only [mul_assoc, mul_right_inj] at h1
  rw [zpow_sub, eq_mul_inv_iff_mul_eq, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  simpa only [mul_assoc] using h1

lemma dis' {i j : ℤ} (h : r ^ i * s ^ j = 1) : r ^ i = 1 :=
  H.dis i (-j) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h)

lemma s_one {i : ℤ} : s ^ i = 1 ↔ r ^ i = 1 := by
  constructor <;> intro h
  · have := H.as i
    rw [h, mul_one, H.a2, zpow_neg] at this
    simpa using this.symm
  · have := H.ar i
    rw [h, mul_one, H.a2, zpow_neg] at this
    simpa using this.symm

lemma aconj (x y : G) : a * (x * y) * a = (a * x * a) * (a * y * a) := by
  simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul]

/-- If `s^t` and its inverse conjugate `r^t` into `⟨r⟩`, then `r^t` and `s^t` commute. -/
lemma comm_of_norm {t k : ℤ} (h : (s ^ t)⁻¹ * r ^ t * s ^ t = r ^ k)
    {l : ℤ} (h' : s ^ t * r ^ t * (s ^ t)⁻¹ = r ^ l) : Commute (r ^ t) (s ^ t) := by
  have h1 := congrArg (fun z => a * z * a) h'
  simp only [H.aconj, H.ar] at h1
  rw [← zpow_neg s, H.as, H.as, neg_neg] at h1
  -- r^{-t} s^{-t} r^t = s^{-l}
  have h2 : r ^ (k - t) = s ^ (-l + t) := by
    rw [zpow_add, ← h1, sub_eq_neg_add, zpow_add, ← h, zpow_neg s]
    simp only [mul_assoc]
  have h3 := H.dis _ _ h2
  have h4 : r ^ k = r ^ t := by rwa [zpow_sub, mul_inv_eq_one] at h3
  rw [h4] at h
  show _ * _ = _ * _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h

/-- `x, x+d, x', x'+d` mixed, and the common gcd of the differences of the third turns
divides `x' - x`. -/
lemma mixed_comm {x x' d y y' z z' : ℤ} (h1 : r ^ x * s ^ x * (r ^ y * w) = 1)
    (h2 : r ^ (x + d) * s ^ (x + d) * (r ^ y' * w) = 1)
    (h3 : r ^ x' * s ^ x' * (r ^ z * w) = 1)
    (h4 : r ^ (x' + d) * s ^ (x' + d) * (r ^ z' * w) = 1) {k l : ℤ}
    (hk : r ^ (x' - x) = r ^ ((y - y') * k)) (hl : r ^ (x' - x) = r ^ ((z - z') * l)) :
    Commute (r ^ (x' - x)) (s ^ (x' - x)) := by
  have e := (H.m1 h1 h2).symm.trans (H.m1 h3 h4)
  have es : s ^ (x' - x) = (s ^ x)⁻¹ * s ^ x' := by rw [sub_eq_neg_add, zpow_add, zpow_neg]
  have e1 : (s ^ (x' - x))⁻¹ * r ^ (y - y') * s ^ (x' - x) = r ^ (z - z') := by
    have := congrArg (fun v => (s ^ x')⁻¹ * v * s ^ x') e
    rw [es, mul_inv_rev, inv_inv]
    simpa [mul_assoc] using this
  have e2 : s ^ (x' - x) * r ^ (z - z') * (s ^ (x' - x))⁻¹ = r ^ (y - y') := by
    rw [← e1]; group
  refine H.comm_of_norm (k := (z - z') * k) (l := (y - y') * l) ?_ ?_
  · rw [hk, zpow_mul, zpow_mul, ← e1]
    have := (conj_zpow (a := (s ^ (x' - x))⁻¹) (b := r ^ (y - y')) (i := k)).symm
    rwa [inv_inv] at this
  · rw [hl, zpow_mul, zpow_mul, ← e2, conj_zpow]

/-- The differences of the third turns have the same order. -/
lemma mixed_order {x x' d y y' z z' : ℤ} (h1 : r ^ x * s ^ x * (r ^ y * w) = 1)
    (h2 : r ^ (x + d) * s ^ (x + d) * (r ^ y' * w) = 1)
    (h3 : r ^ x' * s ^ x' * (r ^ z * w) = 1)
    (h4 : r ^ (x' + d) * s ^ (x' + d) * (r ^ z' * w) = 1) (n : ℤ) :
    r ^ ((y - y') * n) = 1 ↔ r ^ ((z - z') * n) = 1 := by
  have e := (H.m1 h1 h2).symm.trans (H.m1 h3 h4)
  have e' := congrArg (· ^ n) e
  simp only [conj_zpow, ← zpow_mul] at e'
  constructor <;> intro h <;> rw [h] at e'
  · rw [mul_one, mul_inv_cancel, eq_comm, mul_inv_eq_one] at e'
    simpa using e'
  · rw [mul_one, mul_inv_cancel, mul_inv_eq_one] at e'
    simpa using e'

lemma inj_y {x d y : ℤ} (h : r ^ x * s ^ x * (r ^ y * w) = 1) {y' : ℤ}
    (h' : r ^ (x + d) * s ^ (x + d) * (r ^ y' * w) = 1) (hy : r ^ (y - y') = 1) : r ^ d = 1 := by
  have := H.m1 h h'
  rw [hy, mul_one, mul_inv_cancel] at this
  exact H.dis' this

/-- For `r` of odd order: if `x`, `x + t` are mixed and `r^t`, `s^t` commute,
then `r^x s^t r^{-x} = s^t r^{-t}`. -/
lemma shear {x t y y' : ℤ} (C : Commute (r ^ t) (s ^ t)) {N : ℤ} (hN : r ^ (2 * N + 1) = 1)
    (h : r ^ x * s ^ x * (r ^ y * w) = 1)
    (h' : r ^ (x + t) * s ^ (x + t) * (r ^ y' * w) = 1) {κ : ℤ} (hκ : r ^ (y - y') = r ^ (t * κ)) :
    r ^ x * s ^ t * (r ^ x)⁻¹ = s ^ t * (r ^ t)⁻¹ := by
  -- conjugation by `r^x`
  have hm := H.m1 h h'
  rw [hκ] at hm
  have e0 : (s ^ x)⁻¹ * r ^ t * s ^ x = r ^ (t * κ) * (s ^ t)⁻¹ := by
    have := congrArg (fun v => (s ^ x)⁻¹ * v * s ^ x * (s ^ t)⁻¹) hm
    have c1 : s ^ t * s ^ x = s ^ x * s ^ t := (Commute.refl s).zpow_zpow t x |>.eq
    calc _ = (s ^ x)⁻¹ * r ^ t * (s ^ x * s ^ t) * (s ^ t)⁻¹ := by group
      _ = (s ^ x)⁻¹ * (r ^ t * s ^ t) * s ^ x * (s ^ t)⁻¹ := by rw [← c1]; simp only [mul_assoc]
      _ = _ := by rw [this]; group
  have e1 : r ^ x * s ^ t * (r ^ x)⁻¹ = s ^ (t * κ) * (r ^ t)⁻¹ := by
    have := congrArg (fun v => (a * v * a)⁻¹) e0
    simp only [H.aconj, ← zpow_neg, H.as, H.ar, neg_neg] at this
    simp only [mul_inv_rev, ← zpow_neg, neg_neg] at this
    have c2 : r ^ (-t) * s ^ (t * κ) = s ^ (t * κ) * r ^ (-t) := by
      rw [zpow_mul, zpow_neg]; exact (C.inv_left.zpow_right κ).eq
    rw [c2] at this
    simpa only [mul_assoc, zpow_neg] using this
  have cc : ∀ i j : ℤ, Commute (r ^ (t * i)) (s ^ (t * j)) := fun i j => by
    rw [zpow_mul, zpow_mul]; exact (C.zpow_left i).zpow_right j
  -- the reflection `g = b r^{-y}` inverts `r` and maps `s^t` to `r^{-tκ} s^t`
  obtain ⟨g, hg⟩ : ∃ g, g = b * r ^ (-y) := ⟨_, rfl⟩
  have hg' : g = a * (r ^ x * s ^ x) := by
    have h1 : r ^ x * s ^ x = (r ^ y * w)⁻¹ := eq_inv_of_mul_eq_one_left h
    have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
    rw [h1, H.wab, hg]
    simp only [mul_inv_rev, ai, bi, zpow_neg, mul_assoc]
    rw [← mul_assoc a a, H.a2, one_mul]
  have gr : ∀ n : ℤ, g * r ^ n * g⁻¹ = r ^ (-n) := fun n => by
    have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
    rw [hg, mul_inv_rev, bi, ← H.br n]; group
  have gs : g * s ^ t * g⁻¹ = r ^ (t * -κ) * s ^ t := by
    have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    calc g * s ^ t * g⁻¹ = a * (r ^ x * s ^ t * (r ^ x)⁻¹) * a := by
          rw [hg']; nth_rw 4 [← ai]; group
      _ = _ := by
          rw [e1, H.aconj, H.as, ← zpow_neg, H.ar, neg_neg]; congr 2; ring
  have e2 : (r ^ x)⁻¹ * s ^ t * r ^ x = r ^ (t * (κ - κ * κ + 1)) * s ^ (t * κ) := by
    have h1 := congrArg (fun v => g * v * g⁻¹) e1
    have h2 : g * (r ^ x * s ^ t * (r ^ x)⁻¹) * g⁻¹ =
        (g * r ^ x * g⁻¹) * (g * s ^ t * g⁻¹) * (g * r ^ x * g⁻¹)⁻¹ := by group
    have h3 : g * (s ^ (t * κ) * (r ^ t)⁻¹) * g⁻¹ =
        (g * s ^ t * g⁻¹) ^ κ * (g * r ^ t * g⁻¹)⁻¹ := by
      rw [conj_zpow, zpow_mul]; group
    have h4 : (r ^ (t * -κ) * s ^ t) ^ κ = r ^ (t * (-κ * κ)) * s ^ (t * κ) := by
      have := cc (-κ) 1
      rw [mul_one] at this
      rw [this.mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc]
    simp only [h2, h3, gs, gr, h4] at h1
    have h5 : (r ^ x)⁻¹ * s ^ t * r ^ x =
        r ^ (t * κ) * (r ^ (-x) * (r ^ (t * -κ) * s ^ t) * (r ^ (-x))⁻¹) := by
      have : r ^ (-x) * r ^ (t * -κ) = r ^ (t * -κ) * r ^ (-x) := by
        rw [← zpow_add, ← zpow_add, add_comm]
      calc _ = r ^ (t * κ) * r ^ (t * -κ) * r ^ (-x) * s ^ t * (r ^ (-x))⁻¹ := by
            rw [← zpow_add, show t * κ + t * -κ = 0 by ring]; group
        _ = _ := by
          rw [mul_assoc (r ^ (t * κ)), ← this]; simp only [mul_assoc]
    rw [h5, h1]
    have h6 : s ^ (t * κ) * (r ^ (-t))⁻¹ = r ^ t * s ^ (t * κ) := by
      have := (cc 1 κ).eq
      rw [mul_one] at this
      rw [zpow_neg, inv_inv, this]
    rw [mul_assoc, h6, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]
    congr 2; ring
  have k2 : r ^ (t * (1 - κ * κ)) = 1 := by
    have h1 := congrArg (fun v => r ^ x * v * (r ^ x)⁻¹) e2
    have h2 : r ^ x * (r ^ (t * (κ - κ * κ + 1)) * s ^ (t * κ)) * (r ^ x)⁻¹ =
        r ^ (t * (κ - κ * κ + 1)) * (r ^ x * s ^ t * (r ^ x)⁻¹) ^ κ := by
      rw [conj_zpow, ← zpow_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add,
        add_comm]
    have h3 : (s ^ (t * κ) * (r ^ t)⁻¹) ^ κ = s ^ (t * (κ * κ)) * r ^ (t * -κ) := by
      have := (cc (-1) κ).symm
      rw [mul_neg_one, zpow_neg] at this
      rw [this.mul_zpow, inv_zpow, ← zpow_mul, ← zpow_mul, mul_assoc, ← zpow_neg, mul_neg]
    rw [h2, e1, h3, ← (cc (-κ) (κ * κ)).eq, ← mul_assoc (r ^ (t * (κ - κ * κ + 1))),
      ← zpow_add] at h1
    have h4 : r ^ (t * (κ - κ * κ + 1) + t * -κ) * s ^ (t * (κ * κ) + -t) = 1 := by
      rw [zpow_add s, ← mul_assoc, ← h1]; group
    have := H.dis' h4
    rw [← this]; congr 1; ring
  -- conjugation by `r^{2x}`
  have e3 : r ^ (2 * x) * s ^ t * (r ^ (2 * x))⁻¹ = s ^ t * r ^ (t * -(κ + 1)) := by
    have h1 : r ^ (2 * x) * s ^ t * (r ^ (2 * x))⁻¹ =
        (r ^ x * s ^ t * (r ^ x)⁻¹) ^ κ * (r ^ t)⁻¹ := by
      have h0 : r ^ (2 * x) = r ^ x * r ^ x := by rw [two_mul, zpow_add]
      calc _ = r ^ x * (r ^ x * s ^ t * (r ^ x)⁻¹) * (r ^ x)⁻¹ := by rw [h0]; group
        _ = r ^ x * s ^ (t * κ) * (r ^ x)⁻¹ * (r ^ t)⁻¹ := by
            rw [e1]; group
        _ = _ := by rw [conj_zpow, zpow_mul]
    have h3 : (s ^ (t * κ) * (r ^ t)⁻¹) ^ κ = s ^ (t * (κ * κ)) * r ^ (t * -κ) := by
      have := (cc (-1) κ).symm
      rw [mul_neg_one, zpow_neg] at this
      rw [this.mul_zpow, inv_zpow, ← zpow_mul, ← zpow_mul, mul_assoc, ← zpow_neg, mul_neg]
    have h4 : s ^ (t * (κ * κ)) = s ^ t := by
      have := H.s_one.2 k2
      rw [mul_sub, zpow_sub, mul_one, mul_inv_eq_one] at this
      exact this.symm
    rw [h1, e1, h3, h4, mul_assoc, ← zpow_neg, ← zpow_add]; congr 2; ring
  have e4 : (r ^ x)⁻¹ * s ^ t * r ^ x = s ^ t * r ^ (t * -(κ + 1) * N) := by
    have h1 : (s ^ t)⁻¹ * r ^ (2 * x) * s ^ t = r ^ (t * -(κ + 1) + 2 * x) := by
      rw [zpow_add, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e3]; group
    have h2 := conj_zpow (a := (s ^ t)⁻¹) (b := r ^ (2 * x)) (i := N)
    rw [inv_inv, h1, ← zpow_mul, ← zpow_mul] at h2
    have h3 : r ^ (2 * x * N) = (r ^ x)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← zpow_add, show 2 * x * N + x = (2 * N + 1) * x by ring,
        zpow_mul, hN, one_zpow]
    have h4 : r ^ ((t * -(κ + 1) + 2 * x) * N) = r ^ (t * -(κ + 1) * N) * (r ^ x)⁻¹ := by
      rw [← h3, ← zpow_add]; congr 1; ring
    rw [h3, h4] at h2
    -- s⁻¹ r^{-x} s = r^{..} r^{-x}
    have h5 : (r ^ x)⁻¹ * s ^ t * r ^ x = s ^ t * ((s ^ t)⁻¹ * (r ^ x)⁻¹ * s ^ t) * r ^ x := by
      group
    rw [h5, ← h2]; group
  have k1 : s ^ (t * κ) = s ^ t := by
    have h1 := e2.symm.trans e4
    have h2 := (cc (-(κ + 1) * N) 1).eq
    rw [mul_one, ← mul_assoc] at h2
    rw [← h2] at h1
    have h3 : s ^ (t * κ - t) = r ^ (t * -(κ + 1) * N - t * (κ - κ * κ + 1)) := by
      rw [zpow_sub, sub_eq_neg_add, zpow_add, zpow_neg, eq_inv_mul_iff_mul_eq, ← mul_assoc, h1,
        mul_inv_cancel_right]
    have h4 := H.dis _ _ h3.symm
    rw [h4] at h3
    rwa [zpow_sub, mul_inv_eq_one] at h3
  rw [e1, k1]

end Sys
end Dense
