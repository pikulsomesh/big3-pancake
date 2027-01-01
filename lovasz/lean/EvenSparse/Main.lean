import EvenSparse.Setup

/-! The case where `(ar)²` is not the square of an element of `K₀`. -/

namespace EvenSparse

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open Dense (ColCommon)
open Reflection (exists_fl mem_of_map)
open TheoremD hiding Good Good.const Good.connected
open Classical

universe u

/-- **No square root.** `K₀` may have any order, and `(ar)²` is not the square of an element of `K₀`.
This does not depend on the choice of `r` modulo `K₀`. -/
theorem hamilton_cycle_of_not_square {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 10 ^ 10 * (L + 1) ≤ orderOf (b * c) / Nat.card K₀)
    (hsq : ∀ κ ∈ K₀, a * r * (a * r) ≠ κ * κ) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm : K₀.Normal := normal_K H I xa xb xc hK
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  -- `b` and `a` invert the elements of `K₀`
  have bi : ∀ x ∈ Subgroup.zpowers (b * c), b * x * b⁻¹ = x⁻¹ := by
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← conj_zpow, ← inv_zpow]
    congr 1
    rw [mul_inv_rev, ib, ic, ← mul_assoc, I.b2, one_mul]
  have ai : ∀ x ∈ K₀, a * x * a⁻¹ = x⁻¹ := by
    intro x hx
    have h1 := bi _ (hrotK (hnorm.conj_mem x hx (b * a)⁻¹))
    have h4 : a = b * a * b * (b * a)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, braid]
    calc a * x * a⁻¹ = b * a * (b * ((b * a)⁻¹ * x * (b * a)⁻¹⁻¹) * b⁻¹) * (b * a)⁻¹ := by
          conv_lhs => rw [h4]
          group
      _ = x⁻¹ := by rw [h1]; group
  refine hamilton_cycle_of_even_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm ?_
  intro k _ hk
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (c * b) ^ k * b := ⟨_, rfl⟩
  rw [← hρ] at hk hodd
  have hs : c * b = (b * c)⁻¹ := by rw [mul_inv_rev, ib, ic]
  have hsk : (c * b) ^ k ∈ Subgroup.zpowers (b * c) := by
    rw [hs]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) k
  have comm : ∀ x ∈ Subgroup.zpowers (b * c), ∀ y ∈ Subgroup.zpowers (b * c), x * y = y * x := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    rw [← zpow_add, ← zpow_add, add_comm]
  have ri : ∀ x ∈ K₀, ρ * x * ρ⁻¹ = x⁻¹ := by
    intro x hx
    calc ρ * x * ρ⁻¹ = (c * b) ^ k * (b * x * b⁻¹) * ((c * b) ^ k)⁻¹ := by rw [hρ]; group
      _ = x⁻¹ := by
        rw [bi x (hrotK hx), comm _ hsk _ (Subgroup.inv_mem _ (hrotK hx)), mul_inv_cancel_right]
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have ρ2 : ρ * ρ = 1 := by
    have h1 := bi _ hsk
    rw [ib] at h1
    rw [hρ, show (c * b) ^ k * b * ((c * b) ^ k * b) = (c * b) ^ k * (b * (c * b) ^ k * b) by group, h1,
      mul_inv_cancel]
  have ρi : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left ρ2
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = r * ρ := ⟨_, rfl⟩
  rw [← hκ] at hk
  have ρr : ρ = r⁻¹ * κ := by rw [hκ, inv_mul_cancel_left]
  have ρD : ρ ∈ Subgroup.closure {b, c} := by
    rw [ρr]
    refine mul_mem (inv_mem hr) ?_
    have h1 := ((hK _).1 (hnorm.conj_mem κ hk a)).2
    rwa [ia, show a * (a * κ * a) * a = (a * a) * κ * (a * a) by group, I.a2, one_mul, mul_one] at h1
  have aρD : a * ρ * a ∈ Subgroup.closure {b, c} := by
    have h1 : a * ρ * a = (a * r * a)⁻¹ * (a * κ * a) := by
      rw [ρr, mul_inv_rev, mul_inv_rev, ia]
      calc a * (r⁻¹ * κ) * a = a * r⁻¹ * 1 * κ * a := by group
        _ = a * (r⁻¹ * a) * (a * κ * a) := by rw [← I.a2]; simp only [mul_assoc]
    rw [h1]
    exact mul_mem (inv_mem har) ((hK _).1 hk).2
  have hz : a * ρ * (a * ρ) ∈ K₀ := by
    have h1 : a * ρ * (a * ρ) = a * ρ * a * ρ := by group
    refine (hK _).2 ⟨mem_rot H I xa xb xc (h1 ▸ mul_mem aρD ρD) ?_, ?_⟩
    · rcases Int.units_eq_one_or (χ (a * ρ)) with h | h <;> rw [map_mul, h] <;> decide
    · rw [show a * (a * ρ * (a * ρ)) * a = (a * a) * ρ * (a * ρ * a) by group, I.a2, one_mul]
      exact mul_mem ρD aρD
  -- a square root of `(aρ)²`
  obtain ⟨w, wK, hw⟩ : ∃ w ∈ K₀, a * ρ * (a * ρ) = w * w := by
    obtain ⟨t, ht⟩ := hodd
    refine ⟨(a * ρ * (a * ρ)) ^ (t + 1), Subgroup.pow_mem _ hz _, ?_⟩
    rw [← pow_add, show t + 1 + (t + 1) = 2 * t + 1 + 1 by ring, ← ht, pow_succ, pow_orderOf_eq_one,
      one_mul]
  refine hsq (κ⁻¹ * w) (mul_mem (inv_mem hk) wK) ?_
  have hr' : r = κ * ρ := by rw [hκ, mul_assoc, ρ2, mul_one]
  have e1 : a * r * (a * r) = a * κ * a⁻¹ * (a * (ρ * (a⁻¹ * κ * a⁻¹⁻¹) * ρ⁻¹) * a⁻¹) * (a * ρ * (a * ρ)) := by
    rw [hr']; simp only [ia, ρi]
    calc a * (κ * ρ) * (a * (κ * ρ)) = a * κ * ρ * a * κ * ρ := by group
      _ = a * κ * (a * a) * ρ * a * κ * a * (ρ * (a * a) * ρ) * a * ρ := by
        simp only [I.a2, mul_one, ρ2]
        rw [mul_assoc _ a a, I.a2, mul_one]
      _ = _ := by simp only [mul_assoc]
  have e2 : a⁻¹ * κ * a⁻¹⁻¹ = κ⁻¹ := by rw [inv_inv, ia]; have := ai κ hk; rwa [ia] at this
  rw [e1, e2, ri _ (inv_mem hk), inv_inv, ai κ hk, hw]
  have hc' := comm _ (hrotK (inv_mem hk)) _ (hrotK wK)
  calc κ⁻¹ * κ⁻¹ * (w * w) = κ⁻¹ * (κ⁻¹ * w) * w := by group
    _ = κ⁻¹ * (w * κ⁻¹) * w := by rw [hc']
    _ = κ⁻¹ * w * (κ⁻¹ * w) := by group

end EvenSparse
