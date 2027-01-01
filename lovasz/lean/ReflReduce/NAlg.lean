import ReflReduce.Walks
import ReflLiftAb.Quo

/-! The elements of `N = ⟨X, Z⟩` that belong to the cycles. -/

namespace ReflLiftAb.Set'

open ReflLiftAb ReflAbel HardCase

universe u
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {k : ℤ} {d : ℕ} (S : Set' a b c r D k d)
include S

lemma push {g y w : G} (hg : g * g = 1) (h : g * y * g = w) (i : ℤ) : g * y ^ i = w ^ i * g := by
  have e : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
  have h1 : g * y * g⁻¹ = w := by rw [e, h]
  rw [← h1, conj_zpow]; simp [mul_assoc]

lemma aX (i : ℤ) : a * Xx b c d ^ i = Zz a b c d ^ i * a := S.push S.a2 rfl i
lemma aZ (i : ℤ) : a * Zz a b c d ^ i = Xx b c d ^ i * a := S.push S.a2 (by simpa using S.aZa 1) i
lemma bX (i : ℤ) : b * Xx b c d ^ i = Xx b c d ^ (-i) * b := by
  rw [S.push S.b2 (w := (Xx b c d)⁻¹) (by have := S.bs d; rwa [zpow_neg, zpow_natCast] at this) i, inv_zpow, zpow_neg]
lemma bZ' (i : ℤ) : b * Zz a b c d ^ i = Xx b c d ^ (-i) * Zz a b c d ^ i * b := by
  rw [S.push S.b2 S.bZb i, (S.com.inv_left).mul_zpow, inv_zpow, zpow_neg]
lemma rX (i : ℤ) : r * Xx b c d ^ i = Xx b c d ^ (-i) * r := by
  rw [S.push S.rr (w := (Xx b c d)⁻¹) (by have := S.rs d; rwa [zpow_neg, zpow_natCast] at this) i, inv_zpow, zpow_neg]
lemma rZ' (i : ℤ) : r * Zz a b c d ^ i = Zz a b c d ^ (-i) * r := by
  rw [S.push S.rr (w := (Zz a b c d)⁻¹) S.rZ i, inv_zpow, zpow_neg]
lemma ZX (i j : ℤ) : Zz a b c d ^ j * Xx b c d ^ i = Xx b c d ^ i * Zz a b c d ^ j := ((S.cXZ i j).eq).symm

lemma raw : (r * a) * (r * a) = 1 := by
  rw [mul_assoc, ← mul_assoc a, S.ar, mul_assoc r a a, S.a2, mul_one, S.rr]

/-- the curve, first sense -/
lemma w_pos (e : ℤ) : Xx b c d ^ (-e) * r * a * (Xx b c d ^ (-e) * r * a) = Xx b c d ^ (-e) * Zz a b c d ^ e := by
  have : Xx b c d ^ (-e) * r * a * (Xx b c d ^ (-e) * r * a) =
      Xx b c d ^ (-e) * (r * (a * Xx b c d ^ (-e))) * (r * a) := by simp only [mul_assoc]
  rw [this, S.aX, ← mul_assoc r, S.rZ', neg_neg]
  have : Xx b c d ^ (-e) * (Zz a b c d ^ e * r * a) * (r * a) = Xx b c d ^ (-e) * Zz a b c d ^ e * ((r * a) * (r * a)) := by
    simp only [mul_assoc]
  rw [this, S.raw, mul_one]

lemma vv : b * r * a * b * (b * r * a * b) = 1 := by
  have : b * r * a * b * (b * r * a * b) = b * (r * a * (b * b) * (r * a)) * b := by simp only [mul_assoc]
  rw [this, S.b2, mul_one, S.raw, mul_one, S.b2]

lemma bE (i j : ℤ) (w : G) : b * (Xx b c d ^ i * (Zz a b c d ^ j * w)) = Xx b c d ^ (-i - j) * (Zz a b c d ^ j * (b * w)) := by
  rw [← mul_assoc b, S.bX, mul_assoc, ← mul_assoc b, S.bZ', sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
lemma aE (i j : ℤ) (w : G) : a * (Xx b c d ^ i * (Zz a b c d ^ j * w)) = Xx b c d ^ j * (Zz a b c d ^ i * (a * w)) := by
  rw [← mul_assoc a, S.aX, mul_assoc, ← mul_assoc a, S.aZ, ← mul_assoc, ← mul_assoc, S.ZX]; simp only [mul_assoc]
lemma rE (i j : ℤ) (w : G) : r * (Xx b c d ^ i * (Zz a b c d ^ j * w)) = Xx b c d ^ (-i) * (Zz a b c d ^ (-j) * (r * w)) := by
  rw [← mul_assoc r, S.rX, mul_assoc, ← mul_assoc r, S.rZ']; simp only [mul_assoc]

lemma vE (i j : ℤ) (w : G) : b * r * a * b * (Xx b c d ^ i * (Zz a b c d ^ j * w)) =
    Xx b c d ^ (-i) * (Zz a b c d ^ (i + j) * (b * r * a * b * w)) := by
  rw [show b * r * a * b * (Xx b c d ^ i * (Zz a b c d ^ j * w)) = b * (r * (a * (b * (Xx b c d ^ i * (Zz a b c d ^ j * w))))) by
    simp only [mul_assoc], S.bE, S.aE, S.rE, S.bE]
  rw [show -(-i - j) = i + j by ring, show - -j - (i + j) = -i by ring]
  simp only [mul_assoc]

/-- one turn of the curve, second sense -/
lemma u_neg (e : ℤ) : Xx b c d ^ e * (b * r * b) * a * Xx b c d * b * a =
    Xx b c d ^ e * (Zz a b c d ^ (-1 : ℤ) * (b * r * a * b)) := by
  have h1 : Xx b c d ^ e * (b * r * b) * a * Xx b c d * b * a =
      Xx b c d ^ e * (b * (r * (b * (a * (Xx b c d ^ (1 : ℤ) * (Zz a b c d ^ (0 : ℤ) * (b * a))))))) := by
    simp only [zpow_one, zpow_zero, one_mul, mul_assoc]
  have br : b * (a * (b * a)) = a * b := by
    have : b * (a * (b * a)) = (b * a * b) * a := by simp only [mul_assoc]
    rw [this, ← S.braid, mul_assoc, S.a2, mul_one]
  rw [h1, S.aE, S.bE, S.rE, S.bE, br]
  norm_num [mul_assoc]

/-- the curve, second sense -/
lemma w_neg (e : ℤ) : Xx b c d ^ e * (b * r * b) * a * Xx b c d * b * a * (Xx b c d ^ e * (b * r * b) * a * Xx b c d * b * a) =
    Zz a b c d ^ (e - 2) := by
  rw [S.u_neg]
  have h1 : Xx b c d ^ e * (Zz a b c d ^ (-1 : ℤ) * (b * r * a * b)) * (Xx b c d ^ e * (Zz a b c d ^ (-1 : ℤ) * (b * r * a * b))) =
      Xx b c d ^ e * (Zz a b c d ^ (-1 : ℤ) * (b * r * a * b * (Xx b c d ^ e * (Zz a b c d ^ (-1 : ℤ) * (b * r * a * b))))) := by
    simp only [mul_assoc]
  rw [h1, S.vE, S.vv, mul_one, ← mul_assoc (Zz a b c d ^ (-1 : ℤ)), S.ZX, ← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel,
    zpow_zero, one_mul, ← zpow_add]
  congr 1; ring

/-! ### Orders -/

lemma Nt {t : ℕ} (ht : Xx b c d ^ t = 1) : ∀ n ∈ S.N, n ^ t = 1 := by
  rintro _ ⟨i, j, rfl⟩
  have h2 : Zz a b c d ^ (t : ℤ) = 1 := by rw [S.Zpow, zpow_natCast, ht, mul_one, S.a2]
  rw [(S.cXZ i j).mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, mul_comm j, zpow_mul, h2,
    zpow_natCast, ht, one_zpow, one_zpow, one_mul]

lemma ordE {i j : ℤ} (h : IsCoprime j (orderOf (Xx b c d) : ℤ)) :
    orderOf (Xx b c d ^ i * Zz a b c d ^ j) = orderOf (Xx b c d) := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (S.Nt (pow_orderOf_eq_one _) _ ⟨i, j, rfl⟩)) ?_
  set n := orderOf (Xx b c d ^ i * Zz a b c d ^ j) with hn
  have h1 : (Xx b c d ^ i * Zz a b c d ^ j) ^ n = 1 := pow_orderOf_eq_one _
  rw [(S.cXZ i j).mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
  have h2 : Zz a b c d ^ (j * n) ∈ D := by
    rw [eq_inv_of_mul_eq_one_right h1]; exact D.inv_mem (S.XD _)
  have h3 := orderOf_dvd_iff_zpow_eq_one.2 (S.Z_free h2).1
  exact_mod_cast h.symm.dvd_of_dvd_mul_left h3

lemma cardN [Finite G] : Nat.card S.N = orderOf (Xx b c d) * orderOf (Xx b c d) := by
  have h1 : Nat.card (Subgroup.zpowers (Xx b c d)) * Nat.card (Subgroup.zpowers (Zz a b c d)) = Nat.card S.N := by
    rw [← Nat.card_prod]
    refine Nat.card_congr (Equiv.ofBijective (fun p => (⟨p.1.1 * p.2.1, by
      obtain ⟨⟨_, i, rfl⟩, ⟨_, j, rfl⟩⟩ := p; exact ⟨i, j, rfl⟩⟩ : S.N)) ⟨?_, ?_⟩)
    · rintro ⟨⟨_, i, rfl⟩, ⟨_, j, rfl⟩⟩ ⟨⟨_, i', rfl⟩, ⟨_, j', rfl⟩⟩ h
      have h := congrArg Subtype.val h
      change Xx b c d ^ i * Zz a b c d ^ j = Xx b c d ^ i' * Zz a b c d ^ j' at h
      have h2 : Zz a b c d ^ (j - j') = Xx b c d ^ (i' - i) := by
        have e : Xx b c d ^ (i' - i) = (Xx b c d ^ i)⁻¹ * Xx b c d ^ i' := by rw [← zpow_neg, ← zpow_add]; congr 1; ring
        rw [e, zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_inv_cancel_right]
      have h3 := S.Z_free (i := j - j') (by rw [h2]; exact S.XD _)
      have h4 := h3.2
      rw [h2] at h4
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change Xx b c d ^ i = Xx b c d ^ i'
        rw [zpow_sub] at h4; exact (mul_inv_eq_one.1 h4).symm
      · change Zz a b c d ^ j = Zz a b c d ^ j'
        have := h3.2
        rw [zpow_sub] at this; exact mul_inv_eq_one.1 this
    · rintro ⟨_, i, j, rfl⟩
      exact ⟨(⟨_, i, rfl⟩, ⟨_, j, rfl⟩), rfl⟩
  have h2 : orderOf (Zz a b c d) = orderOf (Xx b c d) := by
    have := S.ordE (i := 0) (j := 1) isCoprime_one_left
    rwa [zpow_zero, one_mul, zpow_one] at this
  rw [← h1, Nat.card_zpowers, Nat.card_zpowers, h2]

lemma Ncomm : ∀ x ∈ S.N, ∀ y ∈ S.N, x * y = y * x := by
  rintro _ ⟨i, j, rfl⟩ _ ⟨i', j', rfl⟩
  have h1 : Commute (Xx b c d ^ i * Zz a b c d ^ j) (Xx b c d ^ i' * Zz a b c d ^ j') :=
    (((Commute.refl _).zpow_zpow i i').mul_right (S.cXZ i j')).mul_left
      (((S.cXZ i' j).symm).mul_right ((Commute.refl _).zpow_zpow j j'))
  exact h1.eq

end ReflLiftAb.Set'
