import ReflCells45.Excl

/-! The number of points is not `3m - 9` for `m = 15, 21, 33, 35, 39, 45`, if `n` is prime to `m`. -/

namespace ReflCells45

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **The rotation group.** `a r` and `(cb)ⁿ` satisfy `z² = (zs)³ = 1`, and the rotations have order `|bc| · v`. So `v` is
not `3|bc| - 9`. -/
theorem corner {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
    (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Reflection.Fl a b c D χ r n)
    (hm : orderOf (c * b) ∈ [15, 21, 33, 35, 39, 45]) (hco : Nat.Coprime n (orderOf (c * b)))
    (hv : Nat.card (G ⧸ D) = 3 * (orderOf (c * b) - 3)) : False := by
  have xz : χ (a * r) = 1 := by rw [map_mul, xa, E.sg]; decide
  have xs : χ ((c * b) ^ n) = 1 := by rw [map_pow, map_mul, xb, xc]; simp
  have hr := ReflCells.hr_rot H xa xb xc E
  let z : χ.ker := ⟨a * r, xz⟩
  let s : χ.ker := ⟨(c * b) ^ n, xs⟩
  have hzs : a * r * (c * b) ^ n = a * b := by
    have h1 : r * b = (c * b) ^ n := by rw [E.eq, mul_assoc, I.b2, mul_one]
    have h2 : r * (c * b) ^ n = b := by rw [← h1, ← mul_assoc, E.sq, one_mul]
    rw [mul_assoc, h2]
  have os : orderOf ((c * b) ^ n) = orderOf (c * b) := Nat.Coprime.orderOf_pow hco.symm
  have T : Tri z s (orderOf (c * b)) := by
    refine ⟨Subtype.ext (E.xx H), fun h => ?_, Subtype.ext ?_, ?_, fun i hi => ?_⟩
    · have h1 : a * r = 1 := congrArg Subtype.val h
      have h3 : a = r := by
        have := congrArg (· * r) h1
        simp only [mul_assoc, E.sq, mul_one, one_mul] at this
        exact this
      exact H.a_notMem (h3 ▸ E.mem)
    · change (a * r * (c * b) ^ n) ^ 3 = 1
      rw [hzs, pow_succ, pow_two]
      have h4 : a * b * a = b * a * b := by have := H.aba 1; simpa only [one_mul] using this
      calc a * b * (a * b) * (a * b) = (a * b * a) * (b * a * b) := by simp only [mul_assoc]
        _ = 1 := by
          rw [h4]
          have : b * a * b * (b * a * b) = b * (a * (b * b) * a) * b := by simp only [mul_assoc]
          rw [this, I.b2, mul_one, I.a2, mul_one, I.b2]
    · rw [← os]; exact (orderOf_injective χ.ker.subtype Subtype.coe_injective s).symm
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hi
      have h1 : ((c * b) ^ n) ^ j = a * r * ((c * b) ^ n) ^ i * (a * r) := congrArg Subtype.val hj
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
      refine Subtype.ext ?_
      change ((c * b) ^ n) ^ i = 1
      rw [← zpow_natCast, ← zpow_mul]
      exact hr _ _ h1.symm
  refine T.excl hm ?_
  have hD : Nat.card D = 2 * orderOf (c * b) := by
    rw [H.D_eq, card_dihedral I, ← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2,
      inv_eq_of_mul_eq_one_left I.c2]
  have h1 := D.card_mul_index
  have h2 := χ.ker.card_mul_index
  have h3 : χ.ker.index = 2 := by
    rw [Subgroup.index_ker]
    have : χ.range = ⊤ := by
      rw [MonoidHom.range_eq_top]
      intro y
      rcases Int.units_eq_one_or y with rfl | rfl
      exacts [⟨1, map_one _⟩, ⟨a, xa⟩]
    rw [this]; simp
  rw [h3] at h2
  rw [hD, Subgroup.index, hv, ← h2] at h1
  have h4 : 2 * orderOf (c * b) * (3 * (orderOf (c * b) - 3)) = 3 * orderOf (c * b) * (orderOf (c * b) - 3) * 2 := by ring
  rw [h4] at h1
  exact (Nat.eq_of_mul_eq_mul_right two_pos h1).symm

end ReflCells45
