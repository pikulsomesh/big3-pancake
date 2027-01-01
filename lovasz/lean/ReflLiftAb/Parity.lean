import ReflLiftAb.Neg

/-! If `4 ∣ d`, the quotient has an even number of points. The proof compares signs of the regular representation. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- The sign of an element in the regular representation. -/
lemma sign_reg {H : Type u} [Group H] [Fintype H] [DecidableEq H] (g : H) (hg : g ≠ 1) :
    Equiv.Perm.sign (MulAction.toPermHom H H g) = (-1) ^ (Fintype.card H + Fintype.card H / orderOf g) := by
  set σ := MulAction.toPermHom H H g with hσ
  have h0 : ∀ (n : ℕ) (x : H), (σ ^ n) x = g ^ n * x := fun n x => by
    rw [hσ, ← map_pow]; rfl
  have hs : σ.support = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    rw [Equiv.Perm.mem_support]
    intro h
    have := h0 1 x
    rw [pow_one, pow_one, h] at this
    exact hg (by simpa using this.symm)
  have hc : ∀ n ∈ σ.cycleType, n = orderOf g := by
    intro n hn
    obtain ⟨c, τ, h1, h2, h3, h4⟩ := Equiv.Perm.mem_cycleType_iff.1 hn
    have ho : orderOf σ ∣ orderOf g := orderOf_map_dvd (MulAction.toPermHom H H) g
    refine Nat.dvd_antisymm ((Equiv.Perm.dvd_of_mem_cycleType hn).trans ho) ?_
    obtain ⟨x, hx⟩ := h3.nonempty_support
    have hτ : τ x = x := (h2 x).resolve_left (Equiv.Perm.mem_support.1 hx)
    have h5 : (σ ^ n) x = x := by
      rw [h1, h2.commute.mul_pow, Equiv.Perm.mul_apply, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hτ, ← h4,
        ← h3.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    rw [h0] at h5
    exact orderOf_dvd_of_pow_eq_one (by simpa using h5)
  have h1 : σ.cycleType.sum = Fintype.card H := by rw [Equiv.Perm.sum_cycleType, hs, Finset.card_univ]
  have h2 := Multiset.eq_replicate_card.2 hc
  have h3 : Multiset.card σ.cycleType * orderOf g = Fintype.card H := by
    rw [← h1]; nth_rewrite 2 [h2]; rw [Multiset.sum_replicate, smul_eq_mul]
  rw [Equiv.Perm.sign_of_cycleType, h1, ← h3, Nat.mul_div_cancel _ (orderOf_pos g)]

lemma unit_cube (x : ℤˣ) (h : x ^ 3 = 1) : x = 1 := by
  rcases Int.units_eq_one_or x with h1 | h1
  · exact h1
  · rw [h1] at h; exact absurd h (by decide)

/-- **Parity of the number of points.** -/
lemma even_points {Q : Type u} [Group Q] [Finite Q] {A B C : Q} {D : Subgroup Q} {χ : Q →* ℤˣ} (xa : χ A = -1) (xb : χ B = -1)
    (xc : χ C = -1) (bb : B * B = 1) (cc : C * C = 1) (h3 : (A * B) ^ 3 = 1) {κ : ℤ} (hκ : Odd κ)
    (hr : (A * ((C * B) ^ κ * B)) * (A * ((C * B) ^ κ * B)) = 1) (hr1 : A * ((C * B) ^ κ * B) ≠ 1)
    (hD : Nat.card D = 2 * orderOf (C * B)) (h4 : 4 ∣ orderOf (C * B)) : Even (Nat.card (Q ⧸ D)) := by
  have := Fintype.ofFinite Q
  have : Fintype χ.ker := Fintype.ofFinite _
  set d := orderOf (C * B) with hd
  have d0 : 0 < d := orderOf_pos _
  have hs : χ (C * B) = 1 := by rw [map_mul, xb, xc]; decide
  have ht : χ (A * B) = 1 := by rw [map_mul, xb, xa]; decide
  have hr' : χ (A * ((C * B) ^ κ * B)) = 1 := by rw [map_mul, map_mul, map_zpow, hs, one_zpow, xa, xb]; decide
  let s : χ.ker := ⟨C * B, hs⟩
  let t : χ.ker := ⟨A * B, ht⟩
  let r : χ.ker := ⟨A * ((C * B) ^ κ * B), hr'⟩
  have os : orderOf s = d := by rw [← Subgroup.orderOf_coe]
  have hrel : r = t * s ^ (-κ) := by
    refine Subtype.ext ?_
    change A * ((C * B) ^ κ * B) = A * B * ((s ^ (-κ) : χ.ker) : Q)
    rw [Subgroup.coe_zpow]
    change _ = A * B * (C * B) ^ (-κ)
    have ib : B⁻¹ = B := inv_eq_of_mul_eq_one_left bb
    have ic : C⁻¹ = C := inv_eq_of_mul_eq_one_left cc
    have h1 : (C * B) ^ κ * B = B * (C * B) ^ (-κ) := by
      have h2 := conj_zpow (i := κ) (a := B) (b := C * B)
      rw [ib, show B * (C * B) * B = (C * B)⁻¹ by rw [mul_inv_rev, ib, ic, mul_assoc, mul_assoc, bb, mul_one]] at h2
      rw [zpow_neg, ← inv_zpow, h2]; simp only [mul_assoc]; rw [← mul_assoc B B, bb, one_mul]
    rw [h1, mul_assoc]
  have cH : Fintype.card χ.ker = Nat.card (Q ⧸ D) * d := by
    have h1 := Subgroup.card_mul_index χ.ker
    have h2 : χ.ker.index = 2 := by
      rw [Subgroup.index_ker]
      have : (Set.range χ) = Set.univ := by
        refine Set.eq_univ_of_forall fun x => ?_
        rcases Int.units_eq_one_or x with h | h
        exacts [⟨1, by rw [h, map_one]⟩, ⟨A, by rw [h, xa]⟩]
      have h5 : χ.range = ⊤ := by rw [eq_top_iff]; intro x _; have := this ▸ Set.mem_univ x; exact this
      rw [h5, Subgroup.card_top, Nat.card_eq_fintype_card]; rfl
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
    rw [h2, h3, hD, Nat.card_eq_fintype_card] at h1
    have : Fintype.card χ.ker * 2 = Nat.card (Q ⧸ D) * d * 2 := by rw [h1]; ring
    omega
  let ε : χ.ker →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom χ.ker χ.ker)
  have et : ε t = 1 := unit_cube _ (by
    rw [← map_pow, show t ^ 3 = 1 from Subtype.ext h3, map_one])
  have d1 : 1 < d := by have := Nat.le_of_dvd d0 h4; omega
  have es : ε s = (-1) ^ (Nat.card (Q ⧸ D) * d + Nat.card (Q ⧸ D)) := by
    have h1 := sign_reg s (fun h => by rw [h, orderOf_one] at os; omega)
    rw [os, cH, Nat.mul_div_cancel _ d0] at h1; exact h1
  have er : ε r = 1 := by
    have h1 : orderOf r = 2 := orderOf_eq_prime (by rw [pow_two]; exact Subtype.ext hr) (fun h => hr1 (congrArg Subtype.val h))
    have h2 := sign_reg r (fun h => hr1 (congrArg Subtype.val h))
    obtain ⟨m, hm⟩ := h4
    rw [h1, cH, hm, show Nat.card (Q ⧸ D) * (4 * m) = 2 * (2 * (Nat.card (Q ⧸ D) * m)) by ring, Nat.mul_div_cancel_left _ (by norm_num)] at h2
    refine h2.trans (Even.neg_one_pow ?_)
    exact (even_two_mul _).add (even_two_mul _)
  rw [hrel, map_mul, et, one_mul, map_zpow] at er
  have es' : ε s = 1 := by
    rcases Int.units_eq_one_or (ε s) with h | h
    · exact h
    · rw [h, hκ.neg.neg_one_zpow] at er; exact absurd er (by decide)
  rw [es', eq_comm, neg_one_pow_eq_one_iff_even (by decide)] at es
  have h5 : Even (Nat.card (Q ⧸ D) * d) := ((even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h4))).mul_left _
  exact (Nat.even_add.1 es).1 h5

end ReflLiftAb
