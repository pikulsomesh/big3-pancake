import FewOuter.Main

/-! Sums over a finite group along the orbits of a right multiplication. -/

namespace EvenHalf

open Finset
open Classical

/-- Let `S` be invariant under right multiplication by `t`. If the sum of `Δ` along each orbit in `S` is
`e`, then the sum over `S` is `N • e`, where `N` is the number of orbits. -/
lemma orbit_sum {Q : Type*} {M : Type} [Group Q] [Fintype Q] [AddCommMonoid M] (t : Q)
    (S : Q → Prop) [DecidablePred S]
    (hS : ∀ y, S y → S (y * t)) :
    ∃ N : ℕ, N * orderOf t = (univ.filter S).card ∧ ∀ (Δ : Q → M) (e : M),
      (∀ y, S y → ∑ i ∈ range (orderOf t), Δ (y * t ^ i) = e) → ∑ y ∈ univ.filter S, Δ y = N • e := by
  have k0 : 0 < orderOf t := orderOf_pos t
  have hp : ∀ (i : ℕ) y, S y → S (y * t ^ i) := by
    intro i
    induction i with
    | zero => intro y h; simpa using h
    | succ i ih => intro y h; rw [pow_succ, ← mul_assoc]; exact hS _ (ih y h)
  let ρ : Q → Q := fun y => (QuotientGroup.mk y : Q ⧸ Subgroup.zpowers t).out
  have hρ : ∀ y, ∃ i < orderOf t, y = ρ y * t ^ i := by
    intro y
    have h1 : (QuotientGroup.mk (ρ y) : Q ⧸ Subgroup.zpowers t) = QuotientGroup.mk y :=
      QuotientGroup.out_eq' _
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 (QuotientGroup.eq.1 h1)
    refine ⟨j % orderOf t, Nat.mod_lt _ k0, ?_⟩
    have hj' : t ^ j = (ρ y)⁻¹ * y := hj
    rw [pow_mod_orderOf, hj', mul_inv_cancel_left]
  have hback : ∀ y, ∃ i : ℕ, ρ y = y * t ^ i := by
    intro y
    obtain ⟨i, hi, h⟩ := hρ y
    refine ⟨orderOf t - i, ?_⟩
    conv_rhs => rw [h]
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le, pow_orderOf_eq_one, mul_one]
  have hinv : ∀ y (i : ℕ), ρ (y * t ^ i) = ρ y := by
    intro y i
    have : (QuotientGroup.mk (y * t ^ i) : Q ⧸ Subgroup.zpowers t) = QuotientGroup.mk y :=
      QuotientGroup.mk_mul_of_mem y (Subgroup.npow_mem_zpowers t i)
    change Quotient.out _ = Quotient.out _
    rw [this]
  let T := univ.filter fun y => S y ∧ ρ y = y
  have key : ∀ {M : Type} [AddCommMonoid M] (Δ : Q → M),
      ∑ y ∈ univ.filter S, Δ y = ∑ y ∈ T, ∑ i ∈ range (orderOf t), Δ (y * t ^ i) := by
    intro M _ Δ
    rw [← sum_product']
    symm
    refine sum_bij (fun p _ => p.1 * t ^ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨y, i⟩ h
      simp only [T, mem_product, mem_filter, mem_univ, true_and] at h ⊢
      exact hp _ _ h.1.1
    · rintro ⟨y, i⟩ h ⟨y', i'⟩ h' e
      simp only [T, mem_product, mem_filter, mem_univ, true_and, mem_range] at h h' e
      have e1 := congrArg ρ e
      rw [hinv, hinv, h.1.2, h'.1.2] at e1
      subst e1
      have e2 := pow_injOn_Iio_orderOf (Set.mem_Iio.2 h.2) (Set.mem_Iio.2 h'.2) (mul_left_cancel e)
      rw [e2]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨i, hi, h⟩ := hρ y
      obtain ⟨j, hj⟩ := hback y
      refine ⟨(ρ y, i), ?_, h.symm⟩
      simp only [T, mem_product, mem_filter, mem_univ, true_and, mem_range]
      refine ⟨⟨by rw [hj]; exact hp _ _ hy, ?_⟩, hi⟩
      conv_lhs => rw [hj]
      exact hinv y j
    · exact fun _ _ => rfl
  refine ⟨T.card, ?_, fun Δ e h => ?_⟩
  · have h1 := key (fun _ => (1 : ℕ))
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · rw [key, sum_congr rfl fun y hy => h y (mem_filter.1 hy).2.1, sum_const]

/-- Half of the elements are odd. -/
lemma card_half {Q : Type*} [Group Q] [Fintype Q] {χ : Q →* ℤˣ} {c : Q} (hc : χ c = -1) (c2 : c * c = 1)
    (S : Q → Prop) (hS : ∀ y, S y → S (y * c)) :
    (univ.filter S).card = 2 * (univ.filter fun y => S y ∧ χ y = -1).card := by
  have h1 := card_filter_add_card_filter_not (s := univ.filter S) (fun y => χ y = -1)
  rw [filter_filter, filter_filter] at h1
  have h2 : (univ.filter fun y => S y ∧ ¬ χ y = -1).card = (univ.filter fun y => S y ∧ χ y = -1).card := by
    refine card_bij (fun y _ => y * c) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      refine ⟨hS _ hy.1, ?_⟩
      rw [map_mul, hc, (Int.units_eq_one_or (χ y)).resolve_right hy.2, one_mul]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨y * c, ?_, by rw [mul_assoc, c2, mul_one]⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hS _ hy.1, by rw [map_mul, hc, hy.2]; decide⟩
  omega

end EvenHalf
