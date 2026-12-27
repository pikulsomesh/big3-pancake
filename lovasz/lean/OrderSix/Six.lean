import OrderSix.Face
import FaceSmall.Main
import OrderSix.Checked.J2_6_6
import OrderSix.Checked.J3_6_7
import OrderSix.Checked.J3_6_8

/-! The Hamilton cycle for `|ac| = 6` and `|bc| ≥ 6` (`lovasz/order6/ORDER6.md`, section 7), from
Theorem 1 of `lovasz/FACE_SMALL.md`. -/

namespace OrderSix

universe u

open HardCase PathTheorem

variable {G : Type u} [Group G] {a b c : G} {m : ℕ} {χ : G →* ℤˣ}
variable [Fintype G] [DecidableEq G] (hgen : Subgroup.closure {a, b, c} = ⊤)
include hgen

/-- If `D` has only neighbours `(ac)^i D` with `i ∈ S` on the face, and `S` is small. -/
theorem Ok.cycle_of_few (O : Ok a b c 6 m) (hm : 6 ≤ m) (S : Finset ℕ) (hS : 6 * S.card + 2 < 4 * m)
    (h : ∀ i < 6, i ≠ 0 → i ∉ S → ∀ y ∈ Subgroup.closure {b, c},
      ((y * a : G) : G ⧸ Subgroup.closure {b, c}) ≠ ((a * c) ^ i : G)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := O.I
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid_of_pow I O.h3, O.b_mem⟩, I.c2, rfl, hgen, O.a_notMem⟩
  have H2 : Free2 a b c (Subgroup.closure {b, c}) m :=
    { toPts := H, free := O.free, cardD := by rw [card_dihedral I, O.hm] }
  have hJ : (FaceSmall.faceNbrs a c (Subgroup.closure {b, c})).ncard ≤ S.card := by
    classical
    have hsub : FaceSmall.faceNbrs a c (Subgroup.closure {b, c}) ⊆
        ((S.image fun i => (((a * c) ^ i : G) : G ⧸ Subgroup.closure {b, c})) :
          Set (G ⧸ Subgroup.closure {b, c})) := by
      rintro p ⟨⟨y, hy, rfl⟩, e, he, hp⟩
      -- `e` may be replaced by a power of `ac`
      obtain ⟨r, hr, hre⟩ : ∃ r ∈ Subgroup.zpowers (a * c),
          (e : G ⧸ Subgroup.closure {b, c}) = (r : G) := by
        have J := swap_invs I
        rcases ((dihedral J).2.2 e).1 he with h1 | h1
        · exact ⟨e, h1, rfl⟩
        · refine ⟨e * c, ?_, (QuotientGroup.mk_mul_of_mem _ O.c_mem).symm⟩
          rw [show e * c = e * a * (a * c) by rw [mul_assoc, ← mul_assoc a a, I.a2, one_mul]]
          exact Subgroup.mul_mem _ (by
            have := (dihedral J).2.1 _ h1
            rwa [← mul_assoc, I.a2, one_mul] at this) (Subgroup.mem_zpowers _)
      obtain ⟨i, hi, rfl⟩ : ∃ i < 6, (a * c) ^ i = r := by
        have hfin : IsOfFinOrder (a * c) := isOfFinOrder_of_finite _
        rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf] at hr
        obtain ⟨k, hk, h⟩ := Finset.mem_image.1 hr
        exact ⟨k, O.hl ▸ Finset.mem_range.1 hk, h⟩
      have hy' := hp.symm.trans hre
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨i, ?_, hy'.symm⟩
      have i0 : i ≠ 0 := by
        rintro rfl
        have := QuotientGroup.eq.1 hy'
        rw [pow_zero, mul_one] at this
        exact O.a_notMem ((Subgroup.mul_mem_cancel_left _ hy).1 ((Subgroup.inv_mem_iff _).1 this))
      by_contra hi'
      exact h i hi i0 hi' y hy hy'
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le
  classical
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) := Finset.univ.filter fun p =>
    ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure {b, c}) = p
  have hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
    ((e : G) : G ⧸ Subgroup.closure {b, c}) = p := fun p => by simp [Z]
  have hface := (inter_two I O.c_mem O.free).1
  have hcard : Z.card = 6 := (FaceAny.card_visited I O.c_mem hface hZ).trans O.hl
  have hd := H2.deg_two_m
  have hu : 0 < FaceSmall.unit a (Subgroup.closure {b, c}) := by
    have := FaceSmall.unit_mul (a := a) (D := Subgroup.closure {b, c})
    rw [hd, H2.cardD] at this
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at this
    omega
  refine FaceSmall.hamilton_cycle_of_few_blocked a b c (orderOf_eq_prime (by rw [pow_two, I.a2]) I.a1)
      (orderOf_eq_prime (by rw [pow_two, I.b2]) I.b1) (orderOf_eq_prime (by rw [pow_two, I.c2]) I.c1)
      I.ab I.ac I.bc hgen O.h3 (by rw [O.hl]; decide) (by rw [O.hl]; norm_num) (2 * m) hd
      (by rw [O.hl]; omega) hface Z hZ ?_
  have h1 := FaceSmall.blocked_le H hZ
  rw [hcard] at h1
  have h2 := Nat.mul_le_mul_right (FaceSmall.unit a (Subgroup.closure {b, c})) (Nat.mul_le_mul_left 6 hJ)
  have h3 := Nat.mul_lt_mul_of_pos_right hS hu
  rw [add_mul] at h3
  have h4 : 4 * m * FaceSmall.unit a (Subgroup.closure {b, c}) =
      2 * (2 * m * FaceSmall.unit a (Subgroup.closure {b, c})) := by ring
  omega

variable (X : Odd3 χ a b c)
include X

/-- `|ac| = 6` and `|bc| ≥ 6` -/
theorem cycle_6 (O : Ok a b c 6 m) (hm : 6 ≤ m) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  -- `(ac)^(6-i) D` is not a neighbour if the relations for `i` are excluded
  have ex : ∀ i ≤ 6, (∀ x y, x < 2 * m → y < 2 * m → (x + y) % 2 = 1 → ev a b c (jw (6 - i) x y) ≠ 1) →
      ∀ y ∈ Subgroup.closure {b, c},
        ((y * a : G) : G ⧸ Subgroup.closure {b, c}) ≠ ((a * c) ^ i : G) := by
    intro i hi hJ y hy h
    refine O.relJ X (i := 6 - i) (by omega) hJ hy (QuotientGroup.eq.1 h) ?_
    have h6 : (a * c) ^ (6 - i) * (a * c) ^ i = 1 := by
      have := pow_orderOf_eq_one (a * c)
      rw [O.hl] at this
      rw [← pow_add, Nat.sub_add_cancel hi]; exact this
    have : (a * c) ^ (6 - i) * y * a * ((y * a)⁻¹ * (a * c) ^ i) = (a * c) ^ (6 - i) * (a * c) ^ i := by group
    rw [this, h6]
  rcases (by omega : m = 6 ∨ m = 7 ∨ m = 8 ∨ 9 ≤ m) with rfl | rfl | rfl | h9
  · -- `(ac)⁴D` is not a neighbour, and so `(ac)²D` is not
    have h4 := ex 4 (by norm_num) fun x y hx hy hp he => by
      simpa using O.run run_J2_6_6 (mem_listI hx hy hp) he
    refine O.cycle_of_few hgen hm {1, 3, 5} (by decide) fun i hi h0 hS y hy h => ?_
    rcases (by simp only [Finset.mem_insert, Finset.mem_singleton] at hS; omega : i = 2 ∨ i = 4) with rfl | rfl
    swap
    · exact h4 y hy h
    -- `c` maps `(ac)²D` to `(ac)⁴D`
    refine h4 (c * y) (Subgroup.mul_mem _ O.c_mem hy) ?_
    have h1 := congrArg (fun p => c • p) h
    have e : c * (a * c) ^ 2 = (a * c) ^ 4 * c := by
      have h6 := pow_orderOf_eq_one (a * c)
      rw [O.hl] at h6
      have h7 : (a * c) ^ 4 = ((a * c) ^ 2)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add]; exact h6
      rw [h7, pow_two, mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left O.I.a2,
        inv_eq_of_mul_eq_one_left O.I.c2]
      simp only [mul_assoc, O.I.c2, mul_one]
    rw [mul_assoc]
    refine Eq.trans h1 ?_
    change ((c * (a * c) ^ 2 : G) : G ⧸ Subgroup.closure {b, c}) = _
    rw [e, QuotientGroup.mk_mul_of_mem _ O.c_mem]
  · have h3 := ex 3 (by norm_num) fun x y hx hy hp he => by
      simpa using O.run run_J3_6_7 (mem_listI hx hy hp) he
    refine O.cycle_of_few hgen hm {1, 2, 4, 5} (by decide) fun i hi h0 hS => ?_
    obtain rfl : i = 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hS; omega
    exact h3
  · have h3 := ex 3 (by norm_num) fun x y hx hy hp he => by
      simpa using O.run run_J3_6_8 (mem_listI hx hy hp) he
    refine O.cycle_of_few hgen hm {1, 2, 4, 5} (by decide) fun i hi h0 hS => ?_
    obtain rfl : i = 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hS; omega
    exact h3
  · refine O.cycle_of_few hgen hm {1, 2, 3, 4, 5} (by
      rw [show ({1, 2, 3, 4, 5} : Finset ℕ).card = 5 by decide]; omega) fun i hi h0 hS => ?_
    exact absurd (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hS

end OrderSix
