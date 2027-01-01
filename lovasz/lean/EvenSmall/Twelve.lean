import EvenSmall.Far
import EvenHalf.Main

/-! There is no group with `D ∩ aDa` a group of rotations, 12 points and 10 neighbours of a point. -/

namespace EvenSmall

open Finset HardCase PathTheorem TheoremD FewOuter
open ReflEvenCore (quot_facts mem_rot normal_K)
open HardCase.Pts (smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The case `D ∩ aDa = 1`. -/
lemma no_twelve_free [Fintype G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1)
    (hv : Nat.card (G ⧸ D) = 12) (hD : Nat.card D = 10) : False := by
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  have hm : orderOf (b * c) = 5 := by
    have h1 : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
    rw [← H.D_eq, hD] at h1; omega
  have hk : (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
    rw [Subgroup.mem_bot]
    refine hfree _ hx ?_
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
    rwa [show a * (a * y * a) * a = y by simp only [mul_assoc, ha2, ← mul_assoc a a, one_mul, mul_one]]
  have hn : (nbrs a D).ncard = 10 := by
    have h1 := Explode.card_nbrs (D := D) ha2
    rw [hk, hD, Subgroup.card_bot, mul_one] at h1
    exact h1
  have hfar : far a D = 2 := by have := nbrs_add_far (a := a) (D := D); omega
  obtain ⟨q, hq1, hqn, hfix, ⟨x, hx, hxq⟩, hall⟩ := two_far H (by rw [hv, hn])
  -- `w = axa` exchanges `D` and `q`
  obtain ⟨w, hw⟩ : ∃ w, w = a * x * a := ⟨_, rfl⟩
  have w1 : w • ((1 : G) : G ⧸ D) = q := by
    rw [hw, smul_mk, mul_one, mul_assoc, ← smul_mk, ← hxq, smul_smul, ha2, one_smul]
  have hconj : ∀ y ∈ D, w⁻¹ * y * w ∈ D := by
    intro y hy
    have h1 : y • w • ((1 : G) : G ⧸ D) = w • ((1 : G) : G ⧸ D) := by rw [w1, hfix y hy]
    rw [smul_mk, smul_mk, mul_one] at h1
    have h2 := QuotientGroup.eq.1 h1.symm
    rwa [← mul_assoc] at h2
  have hwq : w • q = ((1 : G) : G ⧸ D) := by
    have h1 : ∀ y ∈ D, y • w • q = w • q := by
      intro y hy
      have : y • w • q = w • (w⁻¹ * y * w) • q := by
        rw [smul_smul, smul_smul]; congr 1; group
      rw [this, hfix _ (hconj y hy)]
    rcases hall (w • q) with h2 | h2 | h2
    · exfalso
      obtain ⟨y, hy, h3⟩ := h2
      have h4 : nbrs a D ⊆ {w • q} := by
        rintro p ⟨z, hz, rfl⟩
        rw [Set.mem_singleton_iff, ← h1 (z * y⁻¹) (D.mul_mem hz (D.inv_mem hy)), h3, smul_mk]
        congr 1; group
      have h5 := Set.ncard_le_ncard h4
      rw [hn, Set.ncard_singleton] at h5
      omega
    · exact h2
    · exfalso
      apply hq1
      rw [← w1] at h2
      have h3 := MulAction.injective w h2
      rw [← w1, h3]
  have x2 : x * x = 1 := by
    refine hfree _ (D.mul_mem hx hx) ?_
    have h1 : (w * w : G) • ((1 : G) : G ⧸ D) = ((1 : G) : G ⧸ D) := by rw [mul_smul, w1, hwq]
    rw [smul_mk, mul_one] at h1
    have h2 := QuotientGroup.eq.1 h1.symm
    rw [inv_one, one_mul] at h2
    have e : w * w = a * (x * x) * a := by
      rw [hw]; calc a * x * a * (a * x * a) = a * x * (a * a) * x * a := by group
        _ = _ := by rw [ha2]; group
    rwa [e] at h2
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left x2
  have w2 : w * w = 1 := by
    rw [hw]; calc a * x * a * (a * x * a) = a * x * (a * a) * x * a := by group
      _ = a * (x * x) * a := by rw [ha2]; group
      _ = 1 := by rw [x2, mul_one, ha2]
  have iw : w⁻¹ = w := inv_eq_of_mul_eq_one_left w2
  -- `w` and `x` commute
  have hxw : w⁻¹ * x * w = x := by
    have h1 : (w⁻¹ * x * w) • ((a : G) : G ⧸ D) = ((x * a : G) : G ⧸ D) := by
      have e : w⁻¹ * x * w * a = a * x⁻¹ * a * x * a * x := by
        rw [hw]
        calc (a * x * a)⁻¹ * x * (a * x * a) * a = a⁻¹ * x⁻¹ * a⁻¹ * x * a * x * (a * a) := by group
          _ = _ := by rw [ha2, ia]; group
      rw [smul_mk, e, QuotientGroup.mk_mul_of_mem _ hx]
      calc ((a * x⁻¹ * a * x * a : G) : G ⧸ D) = a • x⁻¹ • a • ((x * a : G) : G ⧸ D) := by
            rw [smul_mk, smul_mk, smul_mk]; congr 1; group
        _ = _ := by rw [← hxq, smul_smul a a, ha2, one_smul, hfix _ (D.inv_mem hx)]
    rw [smul_mk] at h1
    have h2 := QuotientGroup.eq.1 h1.symm
    have h3 := hfree (x⁻¹ * (w⁻¹ * x * w)) (D.mul_mem (D.inv_mem hx) (hconj x hx)) (by
      rw [mul_inv_rev, ia] at h2
      simpa only [mul_assoc] using h2)
    exact (inv_mul_eq_one.1 h3).symm
  have hcom : x * w = w * x := by
    have h1 := congrArg (w * ·) hxw
    simpa [mul_assoc] using h1
  obtain ⟨z, hz⟩ : ∃ z, z = x * w := ⟨_, rfl⟩
  have z2 : z * z = 1 := by
    rw [hz]; nth_rw 2 [hcom]
    rw [mul_assoc, ← mul_assoc w w, w2, one_mul, x2]
  have hxne : x ≠ 1 := by
    rintro rfl
    rw [one_mul] at hxq
    apply hq1
    have h1 : a • a • q = a • ((a : G) : G ⧸ D) := by rw [hxq]
    rwa [smul_smul, ha2, one_smul, smul_mk, ha2] at h1
  have z1 : z ≠ 1 := by
    intro h
    rw [hz] at h
    have h1 : w = x := by rw [← ix]; exact (inv_eq_of_mul_eq_one_right h).symm
    exact hxne (hfree x hx (by rw [← hw, h1]; exact hx))
  have zχ : χ z = 1 := by
    rw [hz, hw]; simp only [map_mul, xa]; simp
  -- `z` fixes no point
  have zfix : ∀ p : G ⧸ D, z • p ≠ p := by
    intro p hp
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    change z • ((g : G) : G ⧸ D) = (g : G ⧸ D) at hp
    rw [smul_mk] at hp
    have h1 := QuotientGroup.eq.1 hp.symm
    have h2 : χ (g⁻¹ * (z * g)) = 1 := by
      rw [map_mul, map_mul, zχ, one_mul, ← map_mul, inv_mul_cancel, map_one]
    have h3 := orderOf_dvd_of_mem_zpowers (mem_rot H I xa xb xc h1 h2)
    have h4 : orderOf (g⁻¹ * (z * g)) ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      rw [pow_two]; calc g⁻¹ * (z * g) * (g⁻¹ * (z * g)) = g⁻¹ * (z * z) * g := by group
        _ = 1 := by rw [z2]; group)
    rw [hm] at h3
    have h5 : orderOf (g⁻¹ * (z * g)) = 1 := Nat.dvd_one.1 (by
      have := Nat.dvd_gcd h3 h4; simpa using this)
    have h6 := orderOf_eq_one_iff.1 h5
    apply z1
    calc z = g * (g⁻¹ * (z * g)) * g⁻¹ := by group
      _ = 1 := by rw [h6]; group
  -- the count of `FewOuter.card_mul_le`, with one involution to spare
  have hS : ∀ i : ℕ, (c * b) ^ (i : ℤ) * b ∈ D ∧ (c * b) ^ (i : ℤ) * b * ((c * b) ^ (i : ℤ) * b) = 1 ∧
      ∀ y ∈ D, a * (y⁻¹ * ((c * b) ^ (i : ℤ) * b) * y) * a ∉ D := by
    intro i
    have hr : (c * b) ^ (i : ℤ) * b ∈ D :=
      D.mul_mem (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _) H.b_mem
    refine ⟨hr, refl_sq I.b2 I.c2 _, fun y hy h => ?_⟩
    have h1 := hfree _ (D.mul_mem (D.mul_mem (D.inv_mem hy) hr) hy) h
    have h2 : χ (y⁻¹ * ((c * b) ^ (i : ℤ) * b) * y) = -1 := by
      rw [map_mul, map_mul, map_mul, map_zpow, map_mul, xb, xc, mul_right_comm, ← map_mul]
      simp
    rw [h1, map_one] at h2
    exact absurd h2 (by decide)
  have hz' : z ∈ invo a D := by
    refine mem_filter.2 ⟨mem_univ _, z2, ?_⟩
    have : fix D z = 0 := by
      unfold fix
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun p _ => zfix p
    omega
  have h1 : 12 * 5 ≤ ∑ p : G ⧸ D, ((invo a D).filter fun x => x • p = p).card := by
    rw [← hv, Nat.card_eq_fintype_card, ← card_univ, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p _ => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have h5 : ((range 5).image fun i : ℕ => (c * b) ^ (i : ℤ) * b).card = 5 := by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj h
      have hi := mem_range.1 (mem_coe.1 hi)
      have hj := mem_range.1 (mem_coe.1 hj)
      rw [← hm, ← order_cb I.b2 I.c2] at hi hj
      have h := mul_right_cancel h
      simp only [zpow_natCast] at h
      exact pow_injOn_Iio_orderOf hi hj h
    rw [← h5]
    refine card_le_card_of_injOn (fun x => g * x * g⁻¹) (fun x hx => ?_)
      fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h)
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨h1, h2, h3⟩ := hS i
    beta_reduce
    generalize (c * b) ^ (i : ℤ) * b = x at *
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, fix_le ha2 h3 g⟩, ?_⟩)
    · rw [show g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ by group, h2]; group
    · change ((g * x * g⁻¹ * g : G) : G ⧸ D) = g
      rw [inv_mul_cancel_right]; exact QuotientGroup.mk_mul_of_mem _ h1
  have h2 : ∑ p : G ⧸ D, ((invo a D).filter fun x => x • p = p).card ≤ ((invo a D).card - 1) * 2 := by
    simp only [card_filter]
    rw [sum_comm, ← add_sum_erase _ _ hz', ← card_erase_of_mem hz', ← smul_eq_mul]
    have h3 : (∑ p : G ⧸ D, if z • p = p then 1 else 0) = 0 :=
      sum_eq_zero fun p _ => ite_eq_right (zfix p)
    rw [h3, zero_add]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← card_filter, ← hfar]
    exact (mem_filter.1 (mem_of_mem_erase hx)).2.2
  have h3 := card_invo (a := a) (D := D) ha2
  rw [hfar, hD] at h3
  omega

/-- **No 12 points with 10 neighbours each.** -/
lemma no_twelve [Fintype G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hv : Nat.card (G ⧸ D) = 12) (hd : (nbrs a D).ncard = 10) : False := by
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  set K₀ : Subgroup G := D ⊓ D.map (MulAut.conj a).toMonoidHom with hK₀
  have hin : ∀ x, x ∈ K₀ ↔ x ∈ D ∧ a * x * a ∈ D := by
    intro x
    rw [hK₀, Subgroup.mem_inf]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hx'
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rwa [show a * (a * y * a) * a = y by simp only [mul_assoc, ha2, ← mul_assoc a a, one_mul, mul_one]]
    · intro h
      refine Subgroup.mem_map.2 ⟨_, h, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      simp only [mul_assoc, ha2, ← mul_assoc a a, one_mul, mul_one]
  have hz : Subgroup.zpowers (b * c) ≤ D := (Subgroup.zpowers_le).2 (D.mul_mem H.b_mem H.c_mem)
  have hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ D := fun x => by
    rw [hin]; exact ⟨fun h => ⟨hrot x h.1 h.2, h.2⟩, fun h => ⟨hz h.1, h.2⟩⟩
  have hnorm : K₀.Normal := normal_K H I xa xb xc hK
  have hcard : 10 * Nat.card K₀ = Nat.card D := hd ▸ Explode.card_nbrs (D := D) ha2
  have hbcK : b * c ∉ K₀ := fun h => by
    have h4 : orderOf (b * c) ≤ Nat.card K₀ := by
      rw [← Nat.card_zpowers]
      exact Subgroup.card_le_of_le ((Subgroup.zpowers_le).2 h)
    have h5 : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
    rw [← H.D_eq] at h5
    have : 0 < Nat.card K₀ := Nat.card_pos
    omega
  let π : G →* G ⧸ K₀ := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = K₀ := QuotientGroup.ker_mk' _
  obtain ⟨Iq, Hq, hKD, χq, hχ⟩ := quot_facts H I xa xb xc hπ
    (by rw [hk]; exact fun x hx => ((hK x).1 hx).1) (by rwa [hk])
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hvq : Nat.card ((G ⧸ K₀) ⧸ D.map π) = 12 := (Subgroup.index_map_eq _ hπ hKD).trans hv
  have hback : ∀ x, π x ∈ D.map π → x ∈ D := by
    rintro x ⟨y, hy, h⟩
    have h1 : y⁻¹ * x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    exact (D.mul_mem_cancel_left (D.inv_mem hy)).1 (hKD h1)
  refine no_twelve_free Hq Iq (by rw [hχ, xa]) (by rw [hχ, xb]) (by rw [hχ, xc]) ?_ hvq ?_
  · rintro _ ⟨x, hx, rfl⟩ h
    rw [← map_mul, ← map_mul] at h
    have h1 : x ∈ π.ker := by rw [hk, hin]; exact ⟨hx, hback _ h⟩
    exact h1
  · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K₀
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.map π)
    rw [hvq, ] at h3
    rw [hv, ← hcard] at h2
    rw [h2, h3] at h1
    have h4 : Nat.card K₀ * 120 = Nat.card K₀ * (12 * Nat.card (D.map π)) := by linarith
    have := Nat.eq_of_mul_eq_mul_left Nat.card_pos h4
    omega

end EvenSmall
