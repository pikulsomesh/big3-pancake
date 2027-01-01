import EvenEight.Few12

/-! Neighbours have at most two common neighbours, for `D ∩ aDa` a group of rotations of any order. -/

namespace EvenEight

universe u

open Finset HardCase PathTheorem TheoremD
open ReflEvenCore (normal_K quot_facts)
open HardCase.Pts (smul_mk)
open Explode (flag2)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

lemma adj_smul (x : G) {p q : G ⧸ D} (h : Adj a b D p q) : Adj a b D (x • p) (x • q) := by
  obtain ⟨h1, g, h2, h3⟩ := h
  exact ⟨fun h => h1 (MulAction.injective x h), x * g, (Pts.mem_tri_smul x g p).2 h2,
    (Pts.mem_tri_smul x g q).2 h3⟩

/-- `D ∩ aDa` and its normality. -/
lemma kernel_facts [Finite G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c)) :
    ∃ K : Subgroup G, K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ D ∧ a * x * a ∈ D) ∧
      K = D ⊓ D.map (MulAut.conj a).toMonoidHom := by
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  have hin : ∀ x, x ∈ (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) ↔ x ∈ D ∧ a * x * a ∈ D := by
    intro x
    rw [Subgroup.mem_inf]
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
  exact ⟨_, normal_K H I xa xb xc fun x => by
    rw [hin]; exact ⟨fun h => ⟨hrot x h.1 h.2, h.2⟩, fun h => ⟨hz h.1, h.2⟩⟩, hin, rfl⟩

/-- The number of points is a multiple of three: modulo `D ∩ aDa` the group has eight elements for each
point, and `ab` has order three. -/
theorem three_dvd_points [Fintype G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hd : (nbrs a D).ncard = 8) : 3 ∣ Nat.card (G ⧸ D) := by
  obtain ⟨K, hnorm, hin, hKe⟩ := kernel_facts H I xa xb xc hrot
  have hcard : 8 * Nat.card K = Nat.card D := by rw [hKe, ← hd]; exact Explode.card_nbrs (D := D) I.a2
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
  have h3 : Nat.card (G ⧸ K) = Nat.card (G ⧸ D) * 8 := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K)) ?_
    rw [← h1, h2, ← hcard, mul_assoc]
  have h4 : orderOf (((a * b : G)) : G ⧸ K) = 3 := by
    have : _root_.Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ?_ fun h => ?_
    · rw [← QuotientGroup.mk_pow, show (a * b) ^ 3 = (a * b * a) * (b * a * b) by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc], ← H.braid]
      have : a * b * a * (a * b * a) = 1 := by
        simp only [mul_assoc]; simp only [← mul_assoc a a, I.a2, one_mul, ← mul_assoc b b, I.b2]
      rw [this]; rfl
    · have h5 := ((hin _).1 ((QuotientGroup.eq_one_iff _).1 h)).1
      exact H.a_notMem ((D.mul_mem_cancel_right H.b_mem).1 h5)
  have h5 := h4 ▸ orderOf_dvd_natCard ((a * b : G) : G ⧸ K)
  rw [h3] at h5
  exact (Nat.Coprime.dvd_of_dvd_mul_right (by norm_num) h5)

/-- **At most two common neighbours**, if there are more than 12 points. -/
theorem two_of_points [Fintype G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hv : 12 < Nat.card (G ⧸ D)) (hd : (nbrs a D).ncard = 8) : Two a b D := by
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  obtain ⟨K, hnorm, hin, hKe⟩ := kernel_facts H I xa xb xc hrot
  have hcard : 8 * Nat.card K = Nat.card D := by rw [hKe, ← hd]; exact Explode.card_nbrs (D := D) ha2
  have hDm : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
  have hbcK : b * c ∉ K := fun h => by
    have h4 : orderOf (b * c) ≤ Nat.card K := by
      rw [← Nat.card_zpowers]
      exact Subgroup.card_le_of_le ((Subgroup.zpowers_le).2 h)
    rw [← H.D_eq] at hDm
    have : 0 < Nat.card K := Nat.card_pos
    omega
  let π : G →* G ⧸ K := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = K := QuotientGroup.ker_mk' _
  obtain ⟨Iq, Hq, hKD, χq, hχ⟩ := quot_facts H I xa xb xc hπ
    (by rw [hk]; exact fun x hx => hrot x ((hin x).1 hx).1 ((hin x).1 hx).2) (by rwa [hk])
  have hvq : Nat.card ((G ⧸ K) ⧸ D.map π) = Nat.card (G ⧸ D) := Subgroup.index_map_eq _ hπ hKD
  have hback : ∀ x, π x ∈ D.map π → x ∈ D := by
    rintro x ⟨y, hy, h⟩
    have h1 : y⁻¹ * x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    exact (D.mul_mem_cancel_left (D.inv_mem hy)).1 (hKD h1)
  have hm : orderOf (π b * π c) = 4 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.map π)
    rw [hvq] at h3
    rw [← hcard] at h2
    have h4 : Nat.card K * (Nat.card (G ⧸ D) * 8) = Nat.card K * (Nat.card (G ⧸ D) * Nat.card (D.map π)) := by
      rw [← h3, mul_comm _ (Nat.card (G ⧸ K)), ← h1, h2]; ring
    have h5 := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.eq_of_mul_eq_mul_left Nat.card_pos h4)
    have h6 : Nat.card (Subgroup.closure {π b, π c}) = 2 * orderOf (π b * π c) := card_dihedral Iq
    rw [← Hq.D_eq, ← h5] at h6
    omega
  have hfree : ∀ x ∈ D.map π, π a * x * π a ∈ D.map π → x = 1 := by
    rintro _ ⟨x, hx, rfl⟩ h
    rw [← map_mul, ← map_mul] at h
    have h1 : x ∈ π.ker := by rw [hk, hin]; exact ⟨hx, hback _ h⟩
    exact h1
  obtain ⟨r, hr⟩ := one_turn Hq Iq hm (χ := χq) (by rw [hχ, xa]) (by rw [hχ, xb]) (by rw [hχ, xc]) hfree
    (by rw [hvq]; exact hv)
  -- two points with the same turn modulo `K`
  have same : ∀ x ∈ D, ∀ y ∈ D, π x = π y → ((x * a : G) : G ⧸ D) = (y * a : G) := by
    intro x _ y _ h
    have h1 : x⁻¹ * y ∈ K := by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    refine QuotientGroup.eq.2 ?_
    rw [show (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a by rw [mul_inv_rev, ia]; group]
    exact ((hin _).1 h1).2
  intro p q hpq
  obtain ⟨hne, g, hp, hq⟩ := hpq
  obtain ⟨e, rfl, rfl, -⟩ := flag2 H hp hq hne
  have turn : ∀ s, Adj a b D ((e : G) : G ⧸ D) s ∧ Adj a b D ((e * a : G) : G ⧸ D) s →
      ∃ x ∈ D, s = ((e * (x * a) : G) : G ⧸ D) ∧ (π x = π b ∨ π x = r) := by
    rintro s ⟨⟨h1, g1, h2, h3⟩, h4, g2, h5, h6⟩
    obtain ⟨f, k1, k2, -⟩ := flag2 H h2 h3 h1
    obtain ⟨f', l1, l2, -⟩ := flag2 H h5 h6 h4
    obtain ⟨x, hx, hxf⟩ : ∃ x ∈ D, f = e * x := ⟨e⁻¹ * f, QuotientGroup.eq.1 k1.symm, by group⟩
    obtain ⟨y, hy, hyf⟩ : ∃ y ∈ D, f' = e * a * y := ⟨(e * a)⁻¹ * f', QuotientGroup.eq.1 l1.symm, by group⟩
    refine ⟨x, hx, by rw [← k2, hxf, mul_assoc], ?_⟩
    have h7 : (e * x * a)⁻¹ * (e * a * y * a) ∈ D := QuotientGroup.eq.1 (by rw [← hxf, ← hyf, k2, l2])
    obtain ⟨z, hz, hzz⟩ : ∃ z ∈ D, z = (e * x * a)⁻¹ * (e * a * y * a) := ⟨_, h7, rfl⟩
    have h8 : a * x * a = y * a * z⁻¹ := by
      rw [hzz]; simp only [mul_inv_rev, ia, inv_inv, mul_assoc]
      simp only [← mul_assoc a a, ha2, one_mul, mul_inv_cancel_left, inv_mul_cancel_left]
    by_cases hb : π x = π b
    · exact Or.inl hb
    refine Or.inr (hr _ (Subgroup.mem_map_of_mem π hx) (fun h => ?_) hb
      ⟨π y, Subgroup.mem_map_of_mem π hy, π z⁻¹, Subgroup.mem_map_of_mem π (D.inv_mem hz), by
        rw [← map_mul, ← map_mul, h8, map_mul, map_mul]⟩)
    refine h4 ?_
    have h9 := same x hx 1 D.one_mem (by rw [h, map_one])
    rw [← k2, hxf, mul_assoc, ← smul_mk e (x * a), h9, smul_mk, one_mul]
  choose! t ht using turn
  have h1 : (univ.filter fun s => Adj a b D ((e : G) : G ⧸ D) s ∧ Adj a b D ((e * a : G) : G ⧸ D) s).card ≤
      ({π b, r} : Finset (G ⧸ K)).card := by
    refine card_le_card_of_injOn (fun s => π (t s)) (fun s hs => ?_) fun s hs s' hs' h => ?_
    · obtain ⟨-, -, h⟩ := ht s (mem_filter.1 (mem_coe.1 hs)).2
      simpa using h
    · obtain ⟨h1, h2, -⟩ := ht s (mem_filter.1 (mem_coe.1 hs)).2
      obtain ⟨h1', h2', -⟩ := ht s' (mem_filter.1 (mem_coe.1 hs')).2
      rw [h2, h2', ← smul_mk e, ← smul_mk e, same _ h1 _ h1' h]
  exact h1.trans card_le_two

end EvenEight
