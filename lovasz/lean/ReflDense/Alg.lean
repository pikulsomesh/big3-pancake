import Dense.AlgCount
import Mathlib.GroupTheory.OrderOfElement

/-! The solutions `e` of `(sᵉx)³ = 1` for an involution `x` and an element `s` of odd order `m` such
that `⟨s⟩` and `x⟨s⟩x` have trivial intersection: there are at most about `m^(3/4)` of them. -/

namespace ReflDense

open Finset Dense
open scoped Classical

variable {G : Type*} [Group G] {s x : G}

/-- `(sᵉx)³ = 1`. -/
def Sol (s x : G) (e : ℤ) : Prop := x * s ^ e * x = s ^ (-e) * x * s ^ (-e)

section
variable (hx : x * x = 1) (hr : ∀ z : ℤ, ∀ w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
include hx

lemma conj_pow (z : ℤ) : x * s ^ z * x = (x * s * x) ^ z := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have := conj_zpow (i := z) (a := x) (b := s)
  rw [ix] at this; exact this.symm

lemma Sol.eq {e : ℤ} (h : Sol s x e) : s ^ e * (x * s * x) ^ e * s ^ e = x := by
  rw [← conj_pow hx, show x * s ^ e * x = _ from h]
  simp only [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

lemma Sol.neg {e : ℤ} (h : Sol s x e) : Sol s x (-e) := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have h1 := congrArg (·⁻¹) (show x * s ^ e * x = _ from h)
  simp only [mul_inv_rev, ix, ← zpow_neg, ← mul_assoc] at h1
  exact h1

/-- A solution of `(sᵉx)³ = 1`. -/
lemma Sol.cube {e : ℤ} (h : Sol s x e) : (s ^ e * x) ^ 3 = 1 := by
  have h1 : x * s ^ e * x = _ := h
  rw [pow_three]
  calc s ^ e * x * (s ^ e * x * (s ^ e * x)) = s ^ e * (x * s ^ e * x) * s ^ e * x := by
        simp only [mul_assoc]
    _ = s ^ e * s ^ (-e) * x * (s ^ (-e) * s ^ e) * x := by rw [h1]; simp only [mul_assoc]
    _ = 1 := by rw [← zpow_add, ← zpow_add, add_neg_cancel, neg_add_cancel, zpow_zero, one_mul,
        mul_one, hx]

/-- Two solutions with difference `d`. -/
lemma Sol.shift {e d : ℤ} (h : Sol s x e) (h' : Sol s x (e + d)) :
    ((x * s * x) ^ e)⁻¹ * s ^ d * (x * s * x) ^ e = (s ^ d)⁻¹ * ((x * s * x) ^ d)⁻¹ := by
  have h1 := h.eq hx
  have h2 := h'.eq hx
  set v := x * s * x
  rw [← h1, add_comm e d, zpow_add v] at h2
  rw [show s ^ (d + e) = s ^ e * s ^ d by rw [← zpow_add, add_comm]] at h2
  have h3 : s ^ d * (v ^ d * v ^ e) * s ^ d = v ^ e := by
    have : s ^ e * (s ^ d * (v ^ d * v ^ e) * s ^ d) * s ^ e = s ^ e * v ^ e * s ^ e := by
      rw [← h2]
      have c : s ^ d * s ^ e = s ^ e * s ^ d := by rw [← zpow_add, ← zpow_add, add_comm]
      simp only [mul_assoc]; rw [c]
    exact mul_left_cancel (mul_right_cancel this)
  have c : v ^ d * v ^ e = v ^ e * v ^ d := by rw [← zpow_add, ← zpow_add, add_comm]
  rw [c] at h3
  rw [← mul_inv_rev, eq_inv_iff_mul_eq_one]
  calc (v ^ e)⁻¹ * s ^ d * v ^ e * (v ^ d * s ^ d) = (v ^ e)⁻¹ * (s ^ d * (v ^ e * v ^ d) * s ^ d) := by
        group
    _ = 1 := by rw [h3, inv_mul_cancel]

/-- Two pairs of solutions with the same difference. -/
lemma Sol.comm {e e' d : ℤ} (h1 : Sol s x e) (h2 : Sol s x (e + d)) (h3 : Sol s x e')
    (h4 : Sol s x (e' + d)) : Commute ((x * s * x) ^ (e' - e)) (s ^ d) := by
  have k := (h1.shift hx h2).trans (h3.shift hx h4).symm
  set v := x * s * x
  rw [Commute, SemiconjBy, sub_eq_add_neg, zpow_add, zpow_neg]
  have := congrArg (fun t => v ^ e' * t * (v ^ e)⁻¹) k
  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at this ⊢
  exact this

include hr

/-- Solutions whose difference is a commuting one are equal. -/
lemma Sol.rigid (ho : Odd (orderOf s)) {e t : ℤ} (h1 : Sol s x e) (h2 : Sol s x (e + t))
    (hc : Commute ((x * s * x) ^ t) (s ^ t)) : s ^ t = 1 := by
  have k := h1.shift hx h2
  set v := x * s * x with hv
  have ov : orderOf v = orderOf s := by
    have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
    have : v = MulAut.conj x s := by rw [MulAut.conj_apply, ix]
    rw [this]; exact orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective s
  have cv : (v ^ e)⁻¹ * v ^ t * v ^ e = v ^ t := by
    rw [mul_assoc, ← zpow_add, add_comm, zpow_add, inv_mul_cancel_left]
  -- conjugating twice
  have k2 : (v ^ e)⁻¹ * ((v ^ e)⁻¹ * s ^ t * v ^ e) * v ^ e = s ^ t := by
    rw [k]
    calc (v ^ e)⁻¹ * ((s ^ t)⁻¹ * (v ^ t)⁻¹) * v ^ e
        = ((v ^ e)⁻¹ * s ^ t * v ^ e)⁻¹ * ((v ^ e)⁻¹ * v ^ t * v ^ e)⁻¹ := by group
      _ = v ^ t * s ^ t * (v ^ t)⁻¹ := by rw [k, cv]; group
      _ = s ^ t := by rw [hc.eq, mul_inv_cancel_right]
  have c2 : Commute (v ^ e * v ^ e) (s ^ t) := by
    rw [Commute, SemiconjBy]
    nth_rw 1 [← k2]; group
  have c1 : Commute (v ^ e) (s ^ t) := by
    obtain ⟨k, hk⟩ := ho
    have h3 : v ^ e = (v ^ e * v ^ e) ^ (k + 1) := by
      have h4 : v ^ (2 * k + 1) = 1 := by rw [← hk, ← ov]; exact pow_orderOf_eq_one v
      rw [← zpow_add, ← zpow_natCast, ← zpow_mul]
      have : (e + e) * ((k + 1 : ℕ) : ℤ) = e + ((2 * k + 1 : ℕ) : ℤ) * e := by push_cast; ring
      rw [this, zpow_add, zpow_mul, zpow_natCast, h4, one_zpow, mul_one]
    rw [h3]; exact c2.pow_left _
  have k3 : s ^ t = (s ^ t)⁻¹ * (v ^ t)⁻¹ := by
    rw [← k, mul_assoc, ← c1.eq, inv_mul_cancel_left]
  refine hr t (-(t + t)) ?_
  rw [conj_pow hx, zpow_neg, zpow_add]
  have : s ^ t * s ^ t = (v ^ t)⁻¹ := by nth_rw 2 [k3]; rw [mul_inv_cancel_left]
  rw [this, inv_inv]

end

/-- The solutions as residues. -/
noncomputable def solZ (s x : G) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun e => Sol s x (e.val : ℤ)

lemma zpow_val {m : ℕ} [NeZero m] (hm : orderOf s = m) (e d : ZMod m) :
    s ^ (((e + d).val : ℕ) : ℤ) = s ^ ((e.val : ℤ) + d.val) := by
  have key : ∀ N : ℕ, s ^ (N % m) = s ^ N := fun N => by rw [← hm]; exact pow_mod_orderOf s N
  rw [ZMod.val_add, zpow_natCast, key, ← zpow_natCast]
  push_cast; rfl

lemma card_divisors_sq (m : ℕ) : m.divisors.card ^ 2 ≤ 4 * m := by
  have h1 : m.divisors ⊆ (Finset.Icc 1 m.sqrt) ∪ (Finset.Icc 1 m.sqrt).image fun d => m / d := by
    intro d hd
    obtain ⟨h1, h2⟩ := Nat.mem_divisors.1 hd
    have d0 : 0 < d := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero h2)
    have q0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1) d0
    rcases Nat.lt_or_ge m.sqrt d with h | h
    · refine mem_union_right _ (mem_image.2 ⟨m / d, mem_Icc.2 ⟨q0, ?_⟩, Nat.div_div_self h1 h2⟩)
      by_contra hcon
      push Not at hcon
      have h3 := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt hcon)
      rw [Nat.mul_div_cancel' h1] at h3
      exact absurd (Nat.lt_succ_sqrt m) (not_lt.2 h3)
    · exact mem_union_left _ (mem_Icc.2 ⟨d0, h⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((Finset.Icc 1 m.sqrt).image fun d => m / d).card ≤ m.sqrt := by
    refine card_image_le.trans ?_
    simp
  have h4 : m.divisors.card ≤ 2 * m.sqrt := by
    rw [Nat.card_Icc] at h2; omega
  have h5 := Nat.sqrt_le' m
  calc m.divisors.card ^ 2 ≤ (2 * m.sqrt) ^ 2 := Nat.pow_le_pow_left h4 2
    _ = 4 * m.sqrt ^ 2 := by ring
    _ ≤ _ := by omega

section
variable (hx : x * x = 1) (hr : ∀ z : ℤ, ∀ w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
  {m : ℕ} [NeZero m] (hm : orderOf s = m) (ho : Odd m)
include hx hr hm ho

lemma overlap_card (d : ZMod m) : (overlap (solZ s x m) d).card ≤ Nat.gcd d.val m := by
  have m0 : 0 < m := NeZero.pos m
  have g0 : 0 < Nat.gcd d.val m := Nat.gcd_pos_of_pos_right _ m0
  have key : ∀ e ∈ overlap (solZ s x m) d, Sol s x e.val ∧ Sol s x ((e.val : ℤ) + d.val) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_shift.1 he
    have h2 := (mem_filter.1 h2).2
    refine ⟨(mem_filter.1 h1).2, ?_⟩
    unfold Sol at h2 ⊢
    rwa [zpow_neg, zpow_val hm, ← zpow_neg] at h2
  rw [← card_range (Nat.gcd d.val m)]
  refine card_le_card_of_injOn (fun e => e.val % Nat.gcd d.val m)
    (fun e _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ g0))) fun e he e' he' h => ?_
  obtain ⟨a1, a2⟩ := key e (mem_coe.1 he)
  obtain ⟨a3, a4⟩ := key e' (mem_coe.1 he')
  have h : e.val % Nat.gcd d.val m = e'.val % Nat.gcd d.val m := h
  have hc := a1.comm hx a2 a3 a4
  -- the difference is a multiple of `gcd(d, m)`
  have h1 : ((Nat.gcd d.val m : ℕ) : ℤ) ∣ (e'.val : ℤ) - e.val := (Nat.modEq_iff_dvd.1 h)
  obtain ⟨q, hq⟩ := h1
  have h2 : ∃ w : ℤ, s ^ ((e'.val : ℤ) - e.val) = (s ^ (d.val : ℤ)) ^ w := by
    have sm : s ^ m = 1 := by rw [← hm]; exact pow_orderOf_eq_one s
    refine ⟨Nat.gcdA d.val m * q, ?_⟩
    rw [hq, Nat.gcd_eq_gcd_ab, ← zpow_mul, add_mul, zpow_add, mul_assoc, mul_assoc,
      zpow_mul _ (m : ℤ), zpow_natCast s m, sm, one_zpow, mul_one]
  obtain ⟨w, hw⟩ := h2
  have h3 : Commute ((x * s * x) ^ ((e'.val : ℤ) - e.val)) (s ^ ((e'.val : ℤ) - e.val)) := by
    rw [hw]; exact hc.zpow_right w
  have h4 := a1.rigid hx hr (by rwa [hm]) (by rwa [add_sub_cancel]) h3
  rw [zpow_sub, mul_inv_eq_one, zpow_natCast, zpow_natCast] at h4
  refine ZMod.val_injective m (pow_injOn_Iio_orderOf (x := s) ?_ ?_ h4.symm)
  · rw [hm]; exact ZMod.val_lt e
  · rw [hm]; exact ZMod.val_lt e'

/-- **The number of solutions**: at most `2 m^(3/4)`. -/
theorem card_sol : (solZ s x m).card ^ 4 ≤ 16 * m ^ 3 := by
  set A := solZ s x m with hA
  have h1 := sum_shift A
  have h2 : ∑ d : ZMod m, (overlap A d).card ≤ A.card + m * m.divisors.card := by
    have h3 : ∑ d : ZMod m, (overlap A d).card ≤ (overlap A 0).card + ∑ d : ZMod m, Nat.gcd d.val m := by
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod m))]
      refine Nat.add_le_add_left ?_ _
      exact (sum_le_sum fun d _ => overlap_card hx hr hm ho d).trans
        (sum_le_sum_of_subset (erase_subset _ _))
    have h4 := sum_gcd_le (m := m) (fun g => g)
    have h5 : ∑ g ∈ m.divisors, m / g * g = m * m.divisors.card := by
      rw [Finset.sum_congr rfl (g := fun _ => m)
        (fun g hg => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)), sum_const, smul_eq_mul, mul_comm]
    have h6 : (overlap A 0).card ≤ A.card := card_le_card (filter_subset _ _)
    omega
  rw [h1] at h2
  have m0 : 0 < m := NeZero.pos m
  have h7 := card_divisors_sq m
  rcases Nat.lt_or_ge A.card 2 with h | h
  · have : A.card ^ 4 ≤ 1 := by interval_cases A.card <;> norm_num
    have : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ m0
    omega
  · have h8 : A.card ^ 2 ≤ 2 * (m * m.divisors.card) := by nlinarith
    calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
      _ ≤ (2 * (m * m.divisors.card)) ^ 2 := Nat.pow_le_pow_left h8 2
      _ = 4 * m ^ 2 * m.divisors.card ^ 2 := by ring
      _ ≤ 4 * m ^ 2 * (4 * m) := Nat.mul_le_mul_left _ h7
      _ = _ := by ring

end

end ReflDense
