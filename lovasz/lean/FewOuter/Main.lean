import FewOuter.Count
import EvenAll.Main
import EvenAll.Central

/-! At most about `2e²` points if every point has `e` non-neighbours, itself included. So the
conditions on the number of points in `EvenAll` hold automatically. -/

namespace FewOuter

universe u

open Finset HardCase TheoremD PathTheorem Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G}

lemma b_zpow (hb : b * b = 1) (hc : c * c = 1) (j : ℤ) : b * (c * b) ^ j = (c * b) ^ (-j) * b := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  have h1 : b * (c * b) ^ j * b⁻¹ = (b * (c * b) * b⁻¹) ^ j := (conj_zpow).symm
  have h2 : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
    rw [mul_inv_rev, ib, ic, mul_assoc, mul_assoc, hb, mul_one]
  rw [h2, inv_zpow'] at h1
  rw [← h1, inv_mul_cancel_right]

lemma refl_sq (hb : b * b = 1) (hc : c * c = 1) (i : ℤ) : (c * b) ^ i * b * ((c * b) ^ i * b) = 1 := by
  rw [mul_assoc, ← mul_assoc b, b_zpow hb hc, mul_assoc _ b b, hb, mul_one, ← zpow_add,
    add_neg_cancel, zpow_zero]

/-- Conjugates of the reflection `(cb)ⁱb` are `(cb)ʲb` with `j - i` even. -/
lemma conj_refl (hb : b * b = 1) (hc : c * c = 1) (i : ℤ) {y : G}
    (hy : y ∈ Subgroup.closure ({b, c} : Set G)) :
    ∃ j : ℤ, Even (j - i) ∧ y⁻¹ * ((c * b) ^ i * b) * y = (c * b) ^ j * b := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  have st : ∀ y, (∃ j : ℤ, Even (j - i) ∧ y⁻¹ * ((c * b) ^ i * b) * y = (c * b) ^ j * b) →
      ∀ z ∈ ({b, c} : Set G),
        ∃ j : ℤ, Even (j - i) ∧ (y * z)⁻¹ * ((c * b) ^ i * b) * (y * z) = (c * b) ^ j * b := by
    rintro y ⟨j, h1, h2⟩ z hz
    have e : (y * z)⁻¹ * ((c * b) ^ i * b) * (y * z) = z⁻¹ * (y⁻¹ * ((c * b) ^ i * b) * y) * z := by group
    rw [e, h2]
    rcases hz with rfl | rfl
    · refine ⟨-j, by rw [show -j - i = j - i - 2 * j by ring]; exact h1.sub (even_two_mul _), ?_⟩
      rw [ib, mul_assoc, mul_assoc, hb, mul_one, b_zpow hb hc]
    · refine ⟨2 - j, by rw [show 2 - j - i = j - i + 2 * (1 - j) by ring]; exact h1.add (even_two_mul _), ?_⟩
      have h3 : (z * b) ^ j * b * z = (z * b) ^ (j - 1) := by
        rw [zpow_sub_one, mul_inv_rev, ib, ic, mul_assoc]
      have h4 : z = z * b * b := by rw [mul_assoc, hb, mul_one]
      rw [ic, mul_assoc, h3]
      calc z * (z * b) ^ (j - 1) = z * b * (b * (z * b) ^ (j - 1)) := by
            rw [← mul_assoc, ← h4]
        _ = _ := by
            rw [b_zpow hb hc, ← mul_assoc, ← zpow_one_add]; congr 2; ring
  have hs : ∀ z ∈ ({b, c} : Set G), z⁻¹ = z := by
    rintro z (rfl | rfl)
    exacts [ib, ic]
  induction hy using Subgroup.closure_induction_right with
  | one => exact ⟨i, by simp, by simp⟩
  | mul_right h hh y hy ih => exact st h ih y hy
  | mul_inv_cancel h hh y hy ih => rw [hs y hy]; exact st h ih y hy

lemma exists_refl (hb : b * b = 1) (hc : c * c = 1) {r : G}
    (hr : r ∈ Subgroup.closure ({b, c} : Set G)) (hrot : r ∉ Subgroup.zpowers (b * c)) :
    ∃ k : ℤ, r = (c * b) ^ k * b := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  have st : ∀ y, (∃ j : ℤ, y = (c * b) ^ j ∨ y = (c * b) ^ j * b) → ∀ z ∈ ({b, c} : Set G),
      ∃ j : ℤ, y * z = (c * b) ^ j ∨ y * z = (c * b) ^ j * b := by
    rintro y ⟨j, rfl | rfl⟩ z (rfl | rfl)
    · exact ⟨j, Or.inr rfl⟩
    · exact ⟨j + 1, Or.inr (by rw [zpow_add_one, mul_assoc, mul_assoc, hb, mul_one])⟩
    · exact ⟨j, Or.inl (by rw [mul_assoc, hb, mul_one])⟩
    · exact ⟨j - 1, Or.inl (by rw [zpow_sub_one, mul_inv_rev, ib, ic, mul_assoc])⟩
  have hs : ∀ z ∈ ({b, c} : Set G), z⁻¹ = z := by
    rintro z (rfl | rfl)
    exacts [ib, ic]
  have h : ∃ j : ℤ, r = (c * b) ^ j ∨ r = (c * b) ^ j * b := by
    clear hrot
    induction hr using Subgroup.closure_induction_right with
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul_right h hh y hy ih => exact st h ih y hy
    | mul_inv_cancel h hh y hy ih => rw [hs y hy]; exact st h ih y hy
  obtain ⟨j, rfl | rfl⟩ := h
  · refine absurd ?_ hrot
    rw [show c * b = (b * c)⁻¹ by rw [mul_inv_rev, ib, ic]]
    exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
  · exact ⟨j, rfl⟩

lemma cb_mem : c * b ∈ Subgroup.closure ({b, c} : Set G) :=
  Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

lemma refl_mem (i : ℤ) : (c * b) ^ i * b ∈ Subgroup.closure ({b, c} : Set G) :=
  Subgroup.mul_mem _ (Subgroup.zpow_mem _ cb_mem i) (Subgroup.subset_closure (by simp))

end

section
variable {G : Type u} [Group G] [Fintype G] {a b c : G}

omit [Fintype G] in
lemma order_cb (hb : b * b = 1) (hc : c * c = 1) : orderOf (c * b) = orderOf (b * c) := by
  rw [← orderOf_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left hb, inv_eq_of_mul_eq_one_left hc]

/-- **Rotations only.** If `D ∩ aDa` contains only powers of `bc`, there are at most `2e(e + 1)` points. -/
lemma points_le (I : Invs a b c)
    (hrot : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} →
      x ∈ Subgroup.zpowers (b * c)) :
    Nat.card (G ⧸ Subgroup.closure {b, c}) ≤
      2 * far a (Subgroup.closure {b, c}) * (far a (Subgroup.closure {b, c}) + 1) := by
  have hD : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
  have hm := orderOf_pos (b * c)
  have hz : c * b ∈ Subgroup.zpowers (b * c) := by
    rw [show c * b = (b * c)⁻¹ by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have hbn : b ∉ Subgroup.zpowers (b * c) := by
    intro hb
    have hc : c ∈ Subgroup.zpowers (b * c) := by
      have := Subgroup.mul_mem _ hz hb
      rwa [mul_assoc, I.b2, mul_one] at this
    have h1 : Subgroup.closure {b, c} ≤ Subgroup.zpowers (b * c) := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [hb, hc]
    have h2 := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h1)
    rw [hD, Nat.card_zpowers] at h2
    omega
  have h := card_mul_le (D := Subgroup.closure {b, c}) I.a2
    ((range (orderOf (b * c))).image fun i : ℕ => (c * b) ^ (i : ℤ) * b) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      refine ⟨refl_mem _, refl_sq I.b2 I.c2 _, fun y hy h => ?_⟩
      obtain ⟨j, -, hj⟩ := conj_refl I.b2 I.c2 i hy
      rw [hj] at h
      exact hbn ((Subgroup.mul_mem_cancel_left _ (Subgroup.zpow_mem _ hz j)).1 (hrot _ (refl_mem j) h)))
  rw [card_image_of_injOn, card_range, hD] at h
  · refine Nat.le_of_mul_le_mul_right (h.trans (le_of_eq (by ring))) hm
  · intro i hi j hj h
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    rw [← order_cb I.b2 I.c2] at hi hj
    have h := mul_right_cancel h
    simp only [zpow_natCast] at h
    exact pow_injOn_Iio_orderOf hi hj h

/-- **A reflection.** If `D ∩ aDa` contains a reflection `(cb)ᵏb` and only even powers of `cb`, there are
at most `4e(e + 1)` points. -/
lemma points_le_refl (I : Invs a b c) (k : ℤ)
    (hk : a * ((c * b) ^ k * b) * a ∈ Subgroup.closure {b, c})
    (heven : ∀ i : ℤ, a * (c * b) ^ i * a ∈ Subgroup.closure {b, c} → Even i) :
    Nat.card (G ⧸ Subgroup.closure {b, c}) ≤
      4 * far a (Subgroup.closure {b, c}) * (far a (Subgroup.closure {b, c}) + 1) := by
  have hD : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
  have hm := orderOf_pos (b * c)
  obtain ⟨n, hn⟩ : ∃ n, orderOf (b * c) = 2 * n := by
    have := heven (orderOf (c * b)) (by
      rw [zpow_natCast, pow_orderOf_eq_one, mul_one, I.a2]; exact Subgroup.one_mem _)
    rw [order_cb I.b2 I.c2] at this
    obtain ⟨n, hn⟩ := (Int.even_coe_nat _).1 this
    exact ⟨n, by omega⟩
  have h := card_mul_le (D := Subgroup.closure {b, c}) I.a2
    ((range n).image fun i : ℕ => (c * b) ^ (2 * (i : ℤ) + (k + 1)) * b) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      refine ⟨refl_mem _, refl_sq I.b2 I.c2 _, fun y hy h => ?_⟩
      obtain ⟨j, hj1, hj⟩ := conj_refl I.b2 I.c2 (2 * (i : ℤ) + (k + 1)) hy
      rw [hj] at h
      have h2 := Subgroup.mul_mem _ h hk
      rw [show a * ((c * b) ^ j * b) * a * (a * ((c * b) ^ k * b) * a) =
          a * (c * b) ^ (j - k) * a by
        rw [sub_eq_add_neg, zpow_add]
        have e : a * ((c * b) ^ j * b) * a * (a * ((c * b) ^ k * b) * a) =
          a * ((c * b) ^ j * (b * (c * b) ^ k) * b) * a := by
          simp only [mul_assoc, ← mul_assoc a a, I.a2, one_mul]
        rw [e, b_zpow I.b2 I.c2]; simp only [mul_assoc, ← mul_assoc b b, I.b2, one_mul]] at h2
      obtain ⟨u, hu⟩ := hj1
      obtain ⟨w, hw⟩ := heven _ h2
      omega)
  rw [card_image_of_injOn, card_range, hD, hn] at h
  · refine Nat.le_of_mul_le_mul_right (h.trans (le_of_eq (by ring))) (show 0 < n by omega)
  · intro i hi j hj h
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    have ho := order_cb I.b2 I.c2
    have h := mul_right_cancel h
    simp only [zpow_add] at h
    have h := mul_right_cancel h
    have e : ∀ i : ℕ, (c * b) ^ (2 * (i : ℤ)) = (c * b) ^ (2 * i) := fun i => by
      rw [← zpow_natCast]; push_cast; rfl
    simp only [e] at h
    have := pow_injOn_Iio_orderOf (x := c * b) (show 2 * i < _ by omega) (show 2 * j < _ by omega) h
    omega

end

/-- **Few points only with many non-neighbours.** Let `a, b, c` be distinct involutions of a finite
group. Points are the cosets of `D = ⟨b, c⟩`, `v` is their number, and `d` is the number of
neighbours of a point, that is of cosets `xaD` with `x ∈ D`. If `D ∩ aDa` contains only powers of `bc`,
then `v ≤ 2(v - d)(v - d + 1)`. -/
theorem card_points_le {G : Type u} [Group G] [Fintype G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrot : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} →
      x ∈ Subgroup.zpowers (b * c)) :
    Nat.card (G ⧸ Subgroup.closure {b, c}) ≤
      2 * (Nat.card (G ⧸ Subgroup.closure {b, c}) -
        {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard) *
      (Nat.card (G ⧸ Subgroup.closure {b, c}) -
        {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard + 1) :=
  points_le (PathTheorem.invs_of_order ha hb hc hab hac hbc) hrot

/-- **The same with a reflection.** With the notation above, let `D ∩ aDa` contain a reflection `r`
(an element of `D` that is no power of `bc`) and only even powers of `bc`. Then
`v ≤ 4(v - d)(v - d + 1)`. -/
theorem card_points_le_of_reflection {G : Type u} [Group G] [Fintype G] (a b c r : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : r ∈ Subgroup.closure {b, c}) (hra : a * r * a ∈ Subgroup.closure {b, c})
    (hrot : r ∉ Subgroup.zpowers (b * c))
    (heven : ∀ i : ℤ, a * (b * c) ^ i * a ∈ Subgroup.closure {b, c} → Even i) :
    Nat.card (G ⧸ Subgroup.closure {b, c}) ≤
      4 * (Nat.card (G ⧸ Subgroup.closure {b, c}) -
        {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard) *
      (Nat.card (G ⧸ Subgroup.closure {b, c}) -
        {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard + 1) := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have hs : c * b = (b * c)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  obtain ⟨k, rfl⟩ := exists_refl I.b2 I.c2 hr hrot
  refine points_le_refl I k hra fun i hi => ?_
  rw [hs, inv_zpow'] at hi
  exact even_neg.1 (heven _ hi)

/-- **`D ∩ aDa` a group of rotations.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1` and `|bc|` even. Points are the cosets of `D = ⟨b, c⟩`, and `d` is the number of
neighbours of a point, that is of cosets `xaD` with `x ∈ D`. Let `D ∩ aDa` contain only powers of `bc`,
and let `d ≥ 168000`. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_rotations {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hm : Even (orderOf (b * c)))
    (hrot : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} →
      x ∈ Subgroup.zpowers (b * c))
    (hd : 168000 ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine EvenAll.hamilton_cycle_of_rotations_all a b c ha hb hc hab hac hbc hgen h3 hm hrot hd
    (Or.inr (Or.inr ?_))
  have h1 := points_le (PathTheorem.invs_of_order ha hb hc hab hac hbc) hrot
  have h2 := nbrs_add_far (a := a) (D := Subgroup.closure {b, c})
  change 168000 ≤ (nbrs a _).ncard at hd
  change (nbrs a _).ncard + 211 ≤ _
  by_contra h
  have h4 : far a (Subgroup.closure {b, c}) ≤ 210 := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h4) (Nat.add_le_add_right h4 1)
  omega

/-- **A reflection `r` in `D ∩ aDa` with `(rb)² ∈ D ∩ aDa`.** With the notation above (`|bc|` need not
be assumed even), let `r ∈ D ∩ aDa` be no power of `bc`, let `(rb)² ∈ aDa`, let `r` commute with `ab` or
`3` not divide `|bc|`, and let `d ≥ 177031`. Then the Cayley graph for `a, b, c` has a Hamilton
cycle. -/
theorem hamilton_cycle_of_central_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c r : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : r ∈ Subgroup.closure {b, c}) (hra : a * r * a ∈ Subgroup.closure {b, c})
    (hrot : r ∉ Subgroup.zpowers (b * c)) (hK : a * (r * b) ^ 2 * a ∈ Subgroup.closure {b, c})
    (hcomm : Commute r (a * b) ∨ ¬ 3 ∣ orderOf (b * c))
    (hd : 177031 ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine EvenAll.hamilton_cycle_of_central_reflection_all a b c r ha hb hc hab hac hbc hgen h3 hr hra
    hrot hK hcomm (le_trans (by norm_num) hd) ?_
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  change 177031 ≤ (nbrs a _).ncard at hd
  change (nbrs a _).ncard + 211 ≤ _
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, PathTheorem.braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      notMem_of_degree (by omega)⟩
  obtain ⟨k, rfl⟩ := exists_refl I.b2 I.c2 hr hrot
  obtain ⟨N, -, hN⟩ := EvenOverlap.exists_gen H
  have h2 : N ∣ 2 * k := by
    rw [← hN]
    rwa [mul_assoc _ b b, I.b2, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm k] at hK
  have h4 : ¬ N ∣ k := fun h => by
    rw [EvenOverlap.aa_mul H, Subgroup.mul_mem_cancel_left _ ((hN k).2 h)] at hra
    exact EvenOverlap.aba_notMem H hra
  have h5 : Even N := by
    obtain ⟨l, hl⟩ := h2
    rcases Int.even_or_odd' l with ⟨t, rfl | rfl⟩
    · exact absurd ⟨t, by linarith⟩ h4
    · exact ⟨k - N * t, by linarith⟩
  have h1 := points_le_refl I k hra fun i hi => (h5.trans_dvd ((hN i).1 hi))
  have h2 := nbrs_add_far (a := a) (D := Subgroup.closure {b, c})
  by_contra h
  have h4 : far a (Subgroup.closure {b, c}) ≤ 210 := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_refl (far a (Subgroup.closure {b, c}))))
    (Nat.add_le_add_right h4 1)
  omega

end FewOuter
