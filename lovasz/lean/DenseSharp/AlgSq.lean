import Dense.AlgMain
import DenseSharp.AlgPairs

/-! Mixed values with a commuting difference `t` force `|bc| ∣ gcd(t, |bc|)²`; the resulting
inequalities for the numbers of pure and of mixed values. -/

namespace DenseSharp

open Finset Dense
open scoped Classical

variable {G : Type*} [Group G] {a b r s u w : G} {m : ℕ} [NeZero m]

/-- If `x` and `x + t` are mixed and `r^t`, `s^t` commute, then `m ∣ gcd(t, m)²`. -/
lemma sq_dvd (H : Sys a b r s u w) (hm : orderOf r = m) (hodd : Odd m) {t : ZMod m}
    (ht : t ∈ Sys.cset r s m) (hne : (overlap (Sys.mset r s w m) t).Nonempty) :
    m ∣ Nat.gcd t.val m ^ 2 := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
  rw [H.mem_cset hm] at ht
  rw [gcd_cast]
  obtain ⟨N, hN⟩ := hodd
  have hN' : r ^ (2 * (N : ℤ) + 1) = 1 := by
    rw [zpow_one_iff hm, hN]; push_cast; exact dvd_refl _
  obtain ⟨x, hx⟩ := hne
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [mem_shift, ← Int.cast_add, H.mem_mset hm, H.mem_mset hm] at hx
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := hx
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, r ^ (y - y') = r ^ (t * κ) := by
    refine bez hm (gcd_dvd_of hm ?_)
    set n : ℤ := ((m / Int.gcd t m : ℕ) : ℤ)
    have h1 : r ^ (t * n) = 1 := one_of_gcd hm t
    have h2 := congrArg (· ^ n) (H.m1 hy hy')
    simp only [ht.mul_zpow, ← zpow_mul, conj_zpow] at h2
    rw [h1, H.s_one.2 h1, one_mul, eq_comm, mul_inv_eq_one] at h2
    simpa using h2
  have E := H.shear ht hN' hy hy' hκ
  have cx : ∀ n : ℕ, Commute (r ^ x) ((r ^ t) ^ n) := fun n =>
    (Commute.zpow_zpow_self r x t).pow_right n
  have iter : ∀ n : ℕ, (r ^ x) ^ n * s ^ t * ((r ^ x) ^ n)⁻¹ = s ^ t * ((r ^ t) ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (r ^ x) ^ (n + 1) * s ^ t * ((r ^ x) ^ (n + 1))⁻¹
          = r ^ x * ((r ^ x) ^ n * s ^ t * ((r ^ x) ^ n)⁻¹) * (r ^ x)⁻¹ := by
            rw [pow_succ']; group
        _ = (r ^ x * s ^ t * (r ^ x)⁻¹) * (r ^ x * ((r ^ t) ^ n)⁻¹ * (r ^ x)⁻¹) := by
            rw [ih]; group
        _ = s ^ t * (r ^ t)⁻¹ * ((r ^ t) ^ n)⁻¹ := by
            rw [E, (cx n).inv_right.eq]; group
        _ = s ^ t * ((r ^ t) ^ (n + 1))⁻¹ := by
            rw [pow_succ, mul_inv_rev, mul_assoc]
  set g := Int.gcd t m
  obtain ⟨k, hk⟩ := bez (r := r) (m := m) hm (e := t) (t := (g : ℤ)) (dvd_refl _)
  have cg : Commute ((r ^ x) ^ g) (s ^ t) := by
    have : (r ^ x) ^ g = (r ^ t) ^ (k * x) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm x, zpow_mul, hk, ← zpow_mul, ← zpow_mul]
      congr 1; ring
    rw [this]
    exact ht.zpow_left _
  have h1 := iter g
  rw [cg.eq, mul_inv_cancel_right, left_eq_mul, inv_eq_one, ← zpow_natCast, ← zpow_mul,
    zpow_one_iff hm] at h1
  have h2 : (m : ℤ) ∣ (m : ℤ) * g := dvd_mul_right _ _
  have h3 := Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_right, Int.natAbs_natCast] at h3
  rw [pow_two]
  exact h3

lemma sum_gcd_sq_dvd :
    (∑ e : ZMod m, if m ∣ Nat.gcd e.val m * Nat.gcd e.val m then (Nat.gcd e.val m : ℝ) else 0) ≤
      m * tau2 m := by
  have h := sum_gcd_le (m := m) fun g => if m ∣ g * g then g else 0
  have e : ∑ g ∈ m.divisors, m / g * (if m ∣ g * g then g else 0) =
      ∑ g ∈ m.divisors, if m ∣ g * g then m else 0 := by
    refine Finset.sum_congr rfl fun g hg => ?_
    split_ifs
    · exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)
    · rfl
  rw [e] at h
  have h' : ((∑ e : ZMod m, if m ∣ Nat.gcd e.val m * Nat.gcd e.val m then Nat.gcd e.val m else 0 : ℕ)
      : ℝ) ≤ ((∑ g ∈ m.divisors, if m ∣ g * g then m else 0 : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at h'
  refine h'.trans (le_of_eq ?_)
  unfold tau2 divSum t2F
  rw [mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

end DenseSharp
