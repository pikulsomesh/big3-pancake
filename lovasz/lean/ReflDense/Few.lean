import ReflDense.Alg
import Reflection.Heal
import Dense.Defs

/-! For odd `|bc|` two points on a common hexagon have few common neighbours, if `D ∩ aDa`
contains a reflection. -/

namespace ReflDense

open HardCase PathTheorem CoreLoop OddOrders ShortChains Reflection
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H xa xb xc E

/-- Common neighbours of adjacent points are solutions of `((cb)ᵉar)³ = 1`. -/
lemma col_sol [NeZero (orderOf (c * b))] :
    ColCommon a D (solZ (c * b) (a * r) (orderOf (c * b))).card := by
  rintro _ _ ⟨x, rfl, rfl⟩
  set S := solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have h : {p | Nb a D (x : G ⧸ D) p ∧ Nb a D ((x * a : G) : G ⧸ D) p} ⊆
      ((S.image fun e => ((x * (c * b) ^ (e.val : ℤ) * a : G) : G ⧸ D) : Finset (G ⧸ D)) :
        Set (G ⧸ D)) := by
    rintro p ⟨⟨z, h1, h2⟩, h3⟩
    have hd := QuotientGroup.eq.1 h1.symm
    obtain ⟨e, he⟩ := E.pt H (u := x) hd
    rw [mul_inv_cancel_left, h2] at he
    have hv : (c * b) ^ (((e : ZMod (orderOf (c * b))).val : ℕ) : ℤ) = (c * b) ^ e := by
      rw [ZMod.val_intCast, zpow_mod_orderOf]
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(e : ZMod (orderOf (c * b))), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [hv, he]⟩
    have h4 := E.tri H xa xb xc (u := x) (e := e) (by rw [← he]; exact h3)
    unfold Sol
    rw [zpow_neg, hv, ← zpow_neg]; exact h4
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le

/-- **Few common neighbours for odd `|bc|`.** -/
theorem col_odd (ho : Odd (orderOf (c * b))) :
    ∃ L, ColCommon a D L ∧ L ^ 4 ≤ 16 * orderOf (c * b) ^ 3 := by
  haveI : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine ⟨_, col_sol H xa xb xc E, card_sol (E.xx H) (fun z w h => ?_) rfl ho⟩
  have h1 := E.conj_a H z
  rw [h] at h1
  have h2 := E.rot H xa xb xc (-z) (by
    rw [← h1]; exact D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)
  rwa [zpow_neg, inv_eq_one] at h2

/-- For odd `|bc|` the number `-3n` is not a solution. -/
lemma sol_three (ho : Odd (orderOf (c * b))) : ¬ Sol (c * b) (a * r) (-(3 * n : ℤ)) := by
  intro h
  have xx := E.xx H
  have h1 : Sol (c * b) (a * r) (n : ℤ) := E.tri_n H
  have h2 := h1.neg xx
  have hr : ∀ z w : ℤ, a * r * (c * b) ^ z * (a * r) = (c * b) ^ w → (c * b) ^ z = 1 := by
    intro z w h
    have h1 := E.conj_a H z
    rw [h] at h1
    have h2 := E.rot H xa xb xc (-z) (by
      rw [← h1]; exact D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)
    rwa [zpow_neg, inv_eq_one] at h2
  have e1 : (-(3 * n) + 2 * n : ℤ) = -n := by ring
  have e2 : (-n + 2 * n : ℤ) = n := by ring
  have k := Sol.comm xx (d := 2 * n) h (by rw [e1]; exact h2) h2 (by rw [e2]; exact h1)
  rw [show (-n - -(3 * n) : ℤ) = 2 * n by ring] at k
  have k2 := Sol.rigid xx hr ho (t := 2 * n) h2 (by rw [e2]; exact h1) k
  have k3 : (c * b) ^ (2 * n) = 1 := by rw [← zpow_natCast]; exact_mod_cast k2
  obtain ⟨q, hq⟩ := orderOf_dvd_of_pow_eq_one k3
  have := E.n0
  have := E.nm
  have := E.n2
  have q2 : q < 2 := by
    by_contra hcon
    have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 hcon)
    omega
  interval_cases q <;> omega

end

end ReflDense
