import MixedTop.Few

/-! The points of the mixed and of the pure values. All of them are fixed by `a`, and `r^(en) s^(-en)`
moves the point of `z` to the point of `z'` only if `z - z'` is a multiple of `e`. -/

namespace MixedTop

open Finset Dense DenseSharp MixedLow
open scoped Classical

variable {G : Type*} [Group G] {a b r s u w : G} {m : ℕ} [NeZero m]
  {D : Subgroup G} {χ : G →* ℤˣ}

lemma aw (H : Sys a b r s u w) : a * w = w * b := by
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have h1 : w⁻¹ = w * w := inv_eq_of_mul_eq_one_left H.w3
  rw [H.wab, mul_inv_rev, ai, bi] at h1
  symm
  calc w * b = b * (a * b) := by rw [H.wab, mul_assoc]
    _ = b * (b * a * (b * a)) := by rw [h1]
    _ = a * w := by rw [H.wab]; simp only [← mul_assoc, H.b2, one_mul]

lemma refl_of (H : Sys a b r s u w) (K : Dih b r D χ) {x : G} (hx : x ∈ D) (h : χ x = -1) :
    ∃ n : ℤ, x = b * r ^ n := by
  obtain ⟨n, hn⟩ := K.rot (b * x) (D.mul_mem K.bD hx) (by rw [map_mul, K.xb, h]; rfl)
  exact ⟨n, by rw [← hn, ← mul_assoc, H.b2, one_mul]⟩

lemma chi_s (H : Sys a b r s u w) (K : Dih b r D χ) (n : ℤ) : χ (s ^ n) = 1 := by
  have h := H.ar (-n)
  rw [neg_neg] at h
  rw [← h, map_mul, map_mul, map_zpow, K.xr, one_zpow, mul_one, ← map_mul, H.a2, map_one]

omit [NeZero m] in
lemma half (hm : orderOf r = m) (hodd : Odd m) {n : ℤ} (h : r ^ (2 * n) = 1) : r ^ n = 1 := by
  rw [zpow_one_iff hm] at h ⊢
  refine IsCoprime.dvd_of_dvd_mul_left ?_ h
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact_mod_cast (Nat.coprime_two_right.2 hodd)

lemma mixed_fix (H : Sys a b r s u w) (K : Dih b r D χ) {z y : ℤ}
    (h : r ^ z * s ^ z * (r ^ y * w) = 1) : (s ^ z)⁻¹ * a * s ^ z ∈ D := by
  have h1 : a * s ^ z = r ^ (-z) * a := by rw [← H.as, mul_assoc, H.a2, mul_one]
  have h2 : (s ^ z)⁻¹ * a * s ^ z = r ^ y * b := by
    have h3 : (r ^ z * s ^ z)⁻¹ = r ^ y * w := inv_eq_of_mul_eq_one_right h
    rw [mul_assoc, h1, zpow_neg, ← mul_assoc, ← mul_inv_rev, h3, H.wab]
    simp only [mul_assoc, H.a2, mul_one]
  rw [h2]; exact D.mul_mem (D.zpow_mem K.rD _) K.bD

omit [NeZero m] in
/-- Two points of mixed values. -/
lemma mixed_inj (H : Sys a b r s u w) (K : Dih b r D χ)
    (xa : χ a = -1) {z z' y' : ℤ} (h' : r ^ z' * s ^ z' * (r ^ y' * w) = 1) {t : ℤ}
    (h : (s ^ z')⁻¹ * (r ^ t * s ^ (-t) * s ^ z) ∈ D) :
    r ^ (z - z') = r ^ (2 * t) := by
  have h1 : a * s ^ z' = r ^ (-z') * a := by rw [← H.as, mul_assoc, H.a2, mul_one]
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have h2 := mixed_fix H K h'
  have h3 : a * (r ^ (z' + t) * s ^ (z - t)) ∈ D := by
    have h4 := D.mul_mem (D.inv_mem h2) h
    have h5 : ((s ^ z')⁻¹ * a * s ^ z')⁻¹ * ((s ^ z')⁻¹ * (r ^ t * s ^ (-t) * s ^ z)) =
        a * (r ^ (z' + t) * s ^ (z - t)) := by
      rw [mul_assoc, h1, sub_eq_neg_add, zpow_add s, zpow_add r]
      simp only [mul_inv_rev, ai, zpow_neg, inv_inv, mul_assoc, mul_inv_cancel_left]
    rwa [h5] at h4
  obtain ⟨n, hn⟩ := refl_of H K h3 (by
    rw [map_mul, map_mul, xa, map_zpow, K.xr, one_zpow, chi_s H K, one_mul, mul_one])
  have h6 : r ^ (z' + t) * s ^ (z - t) = a * b * r ^ n := by
    rw [mul_assoc, ← hn, ← mul_assoc a a, H.a2, one_mul]
  have h7 : r ^ (z - t) * s ^ (z' + t) = a * b * r ^ n := by
    have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
    have h9 : r ^ (-n) * b = b * r ^ n := by
      have := H.br (-n)
      rw [neg_neg] at this
      rw [← this]; simp only [← mul_assoc, H.b2, one_mul]
    have e1 : a * (r ^ (z' + t) * s ^ (z - t)) * a = b * r ^ n * a := by rw [hn]
    rw [H.aconj, H.ar, H.as] at e1
    have e2 := congrArg (·⁻¹) e1
    simp only [mul_inv_rev, zpow_neg, inv_inv, ai, bi] at e2
    rw [e2, ← zpow_neg, h9, mul_assoc]
  have h8 : r ^ (z - t - (z' + t)) = s ^ (z - t - (z' + t)) := by
    calc _ = (r ^ (z' + t))⁻¹ * (r ^ (z - t) * s ^ (z' + t)) * (s ^ (z' + t))⁻¹ := by group
      _ = (r ^ (z' + t))⁻¹ * (r ^ (z' + t) * s ^ (z - t)) * (s ^ (z' + t))⁻¹ := by rw [h7, ← h6]
      _ = _ := by group
  have h9 := H.dis _ _ h8
  rw [show z - t - (z' + t) = z - z' - 2 * t by ring, zpow_sub, mul_inv_eq_one] at h9
  exact h9

lemma wr (H : Sys a b r s u w) (n : ℤ) : w⁻¹ * r ^ n = s ^ n * w⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← H.rw_, mul_inv_cancel_right]

lemma bs (H : Sys a b r s u w) (n : ℤ) : b * s ^ n * b = u ^ (-n) ∧ b * u ^ n * b = s ^ (-n) := by
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have e1 : b * w = a := by rw [H.wab, ← mul_assoc, H.b2, one_mul]
  have key : ∀ n : ℤ, b * s ^ n * b = u ^ (-n) := by
    intro n
    have h1 : s ^ n = w⁻¹ * r ^ n * w := by rw [mul_assoc, H.rw_, inv_mul_cancel_left]
    have h2 : u ^ (-n) = w * r ^ (-n) * w⁻¹ := by rw [← H.uw, mul_inv_cancel_right]
    have h3 : b * w⁻¹ = w * b := by
      rw [H.wab, mul_inv_rev, ai, bi]
      have := aw H
      rw [H.wab] at this
      simp only [mul_assoc] at this ⊢
    have h4 : w * b = b * w⁻¹ := h3.symm
    rw [h1, h2, ← H.br n]
    calc b * (w⁻¹ * r ^ n * w) * b = b * w⁻¹ * r ^ n * (w * b) := by simp only [mul_assoc]
      _ = _ := by rw [h3]; nth_rw 2 [h4]; simp only [mul_assoc]
  refine ⟨key n, ?_⟩
  have h := key (-n)
  rw [neg_neg] at h
  rw [← h]
  simp only [mul_assoc, H.b2, mul_one]
  rw [← mul_assoc, H.b2, one_mul]

lemma pure_fix (H : Sys a b r s u w) (K : Dih b r D χ) {p : ℤ} (h : r ^ p * u ^ p * s ^ p = 1) :
    (r ^ p * w)⁻¹ * a * (r ^ p * w) ∈ D ∧ (r ^ p * w)⁻¹ * (s ^ (-p) * w) ∈ D := by
  have e1 : a * r ^ p = s ^ (-p) * a := by rw [← H.ar, mul_assoc, H.a2, mul_one]
  have e2 : (r ^ p * w)⁻¹ * (s ^ (-p) * w) = r ^ p := by
    have h1 : (u ^ p * s ^ p)⁻¹ = r ^ p := by
      rw [mul_assoc] at h; exact (eq_inv_of_mul_eq_one_left h).symm
    rw [mul_inv_rev, ← zpow_neg, wr H, H.sw, ← h1, mul_inv_rev, zpow_neg, zpow_neg]
    simp only [mul_assoc, inv_mul_cancel_left]
  have h2 : (r ^ p * w)⁻¹ * (s ^ (-p) * w) ∈ D := by rw [e2]; exact D.zpow_mem K.rD _
  refine ⟨?_, h2⟩
  have e3 : (r ^ p * w)⁻¹ * a * (r ^ p * w) = (r ^ p * w)⁻¹ * (s ^ (-p) * w) * b := by
    rw [mul_assoc, ← mul_assoc a, e1, mul_assoc _ a, aw H]; simp only [mul_assoc]
  rw [e3]; exact D.mul_mem h2 K.bD

/-- Two points of pure values. -/
lemma pure_inj (H : Sys a b r s u w) (K : Dih b r D χ) {p p' : ℤ}
    (h0 : r ^ p * u ^ p * s ^ p = 1) {t : ℤ}
    (h : (r ^ p' * w)⁻¹ * (r ^ t * s ^ (-t) * (r ^ p * w)) ∈ D) :
    r ^ (p - p') = r ^ (2 * -t) := by
  have h3 : s ^ (-(p' - t)) * u ^ (-(p + t)) ∈ D := by
    have h4 := D.mul_mem h (pure_fix H K h0).2
    have h5 : (r ^ p' * w)⁻¹ * (r ^ t * s ^ (-t) * (r ^ p * w)) * ((r ^ p * w)⁻¹ * (s ^ (-p) * w)) =
        s ^ (-(p' - t)) * u ^ (-(p + t)) := by
      calc _ = w⁻¹ * r ^ (-(p' - t)) * (s ^ (-(p + t)) * w) := by group
        _ = _ := by rw [wr H, H.sw, mul_assoc, inv_mul_cancel_left]
    rwa [h5] at h4
  have cw : χ (u ^ (-(p + t))) = 1 := by
    have h := (bs H (p + t)).1
    rw [← h, map_mul, map_mul, chi_s H K, K.xb]; rfl
  obtain ⟨n, hn⟩ := K.rot _ h3 (by rw [map_mul, chi_s H K, cw, one_mul])
  have h6 : u ^ (p' - t) * s ^ (p + t) = r ^ (-n) := by
    have h7 : b * (s ^ (-(p' - t)) * u ^ (-(p + t))) * b = r ^ (-n) := by rw [hn, H.br]
    rw [← h7]
    calc _ = (b * s ^ (-(p' - t)) * b) * (b * u ^ (-(p + t)) * b) := by
          rw [(bs H _).1, (bs H _).2, neg_neg, neg_neg]
      _ = _ := by simp only [mul_assoc]; rw [← mul_assoc b b, H.b2, one_mul]
  have h7 : u ^ (p + t) * s ^ (p' - t) = r ^ (-n) := by
    rw [zpow_neg r, ← hn, mul_inv_rev, zpow_neg, zpow_neg, inv_inv, inv_inv]
  have h8 : u ^ (p + t - (p' - t)) = s ^ (p + t - (p' - t)) := by
    calc _ = (u ^ (p' - t))⁻¹ * (u ^ (p + t) * s ^ (p' - t)) * (s ^ (p' - t))⁻¹ := by group
      _ = (u ^ (p' - t))⁻¹ * (u ^ (p' - t) * s ^ (p + t)) * (s ^ (p' - t))⁻¹ := by rw [h7, ← h6]
      _ = _ := by group
  have h9 : r ^ (p + t - (p' - t)) = s ^ (p + t - (p' - t)) := by
    have h10 := H.sw (p + t - (p' - t))
    rw [h8, ← H.rw_, mul_left_inj] at h10
    exact h10.symm
  have h10 := H.dis _ _ h9
  rw [show p + t - (p' - t) = p - p' - 2 * -t by ring, zpow_sub, mul_inv_eq_one] at h10
  exact h10

end MixedTop
