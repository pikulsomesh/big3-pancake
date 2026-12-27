import Reflection.Heal
import Reflection.Tree

/-! The structure `D ∩ aDa = {1, r}` for a reflection `r`, without the condition `(rb)² ≠ 1` of
`Reflection.Fl`. The lemmas are the same as in the folder `Reflection`. -/

namespace EvenRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- `D ∩ aDa = {1, r}`, where `r = (cb)ⁿ b` is a reflection of `D` that commutes with `a`. -/
structure Fl (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (r : G) (n : ℕ) : Prop where
  mem : r ∈ D
  sg : χ r = -1
  com : a * r = r * a
  sq : r * r = 1
  only : ∀ x ∈ D, a * x * a ∈ D → x = 1 ∨ x = r
  eq : r = (c * b) ^ n * b
  n0 : 0 < n
  nm : n < orderOf (c * b)

section
variable (H : Pts a b c D) (E : Fl a b c D χ r n)
include H E

/-- Two elements with the same point and the same `a`-neighbour. -/
lemma Fl.flag {x y : G} (h : (x : G ⧸ D) = y) (h' : ((x * a : G) : G ⧸ D) = (y * a : G)) :
    y = x ∨ y = x * r := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have k1 := QuotientGroup.eq.1 h
  have k2 := QuotientGroup.eq.1 h'
  rw [show (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a by rw [mul_inv_rev, ia]; group] at k2
  rcases E.only _ k1 k2 with h1 | h1
  · exact Or.inl (inv_mul_eq_one.1 h1).symm
  · exact Or.inr (by rw [← h1, mul_inv_cancel_left])


/-- Two points are on at most two hexagons, by elements. -/
lemma card_two2 [Fintype G] {p q : G ⧸ D} (h : p ≠ q) :
    (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 12 := by
  by_cases h0 : ∃ e, p ∈ tri a b D e ∧ q ∈ tri a b D e
  swap
  · rw [filter_eq_empty_iff.2 fun e _ he => h0 ⟨e, he⟩]; simp
  obtain ⟨e, h1, h2⟩ := h0
  obtain ⟨x, -, x2, x3⟩ := step_tri H h1 h2 h
  have : (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e) ⊆
      (univ.filter fun y => hx a b y = hx a b x) ∪ univ.filter fun y => hx a b y = hx a b (x * r) := by
    intro e' he'
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 he'
    obtain ⟨y, y1, y2, y3⟩ := step_tri H h1' h2' h
    rcases E.flag H (x2.trans y2.symm) (x3.trans y3.symm) with rfl | rfl
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, y1.symm⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y1.symm⟩)
  have h3 := (card_le_card this).trans (card_union_le _ _)
  have h4 := card_hx (a := a) (b := b) H x
  have h5 := card_hx (a := a) (b := b) H (x * r)
  omega

variable (hD : Nat.card D = 2 * orderOf (c * b))
include hD

lemma nbrs_card2 [Fintype G] : (nbrs a D).ncard = orderOf (c * b) := by
  have h1 := Explode.card_nbrs (D := D) H.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have hr : r ≠ 1 := fun h => by
    have := E.sg; rw [h, map_one] at this; exact absurd this (by decide)
  have h2 : ((D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) = {1, r} := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      refine E.only x hx ?_
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rwa [show a * (a * y * a) * a = (a * a) * y * (a * a) by simp only [mul_assoc], H.a2, one_mul,
        mul_one]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · refine ⟨E.mem, Subgroup.mem_map.2 ⟨x, E.mem, ?_⟩⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
        rw [E.com, mul_assoc, H.a2, mul_one]
  have h3 : Nat.card (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, h2, Set.ncard_pair hr.symm]
  rw [h3, hD] at h1
  omega

end

section algebra
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)

include H E in
/-- `r` inverts the rotations. -/
lemma Fl.conj (z : ℤ) : r * (c * b) ^ z * r = (c * b) ^ (-z) := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have h1 : ∀ z : ℤ, b * (c * b) ^ z * b = (c * b) ^ (-z) := fun z => by
    have h2 := conj_zpow (i := z) (a := b) (b := c * b)
    rw [ib, show b * (c * b) * b = (c * b)⁻¹ by
      rw [mul_inv_rev, ib, ic, mul_assoc, mul_assoc, H.b2, mul_one]] at h2
    rw [← h2, inv_zpow, zpow_neg]
  have h2 : r * (c * b) ^ z * r = (c * b) ^ (n : ℤ) * (b * (c * b) ^ (z + n) * b) := by
    rw [zpow_add, zpow_natCast]
    nth_rw 1 2 [E.eq]
    simp only [mul_assoc]
  rw [h2, h1, ← zpow_add]; congr 1; ring

include H E in
/-- `x = ar` is an involution that commutes with `r`. -/
lemma Fl.xx : a * r * (a * r) = 1 := by
  rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]

include H E in
lemma Fl.conj_a (z : ℤ) : a * r * (c * b) ^ z * (a * r) = a * (c * b) ^ (-z) * a := by
  rw [← E.conj H z]
  nth_rw 2 [E.com]
  simp only [mul_assoc]

include H xa xb xc E

/-- A rotation that `a` takes to `D` is trivial. -/
lemma Fl.rot (z : ℤ) (h : a * (c * b) ^ z * a ∈ D) : (c * b) ^ z = 1 := by
  refine (E.only _ (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) z) h).resolve_right fun h1 => ?_
  have := congrArg χ h1
  rw [E.sg, map_zpow, map_mul, xb, xc] at this
  simp at this

/-- In a relation of three steps the first and the last turn agree. -/
lemma Fl.eq3 {A B C : ℤ} (h : (c * b) ^ A * (a * r) * (c * b) ^ B * (a * r) * (c * b) ^ C * (a * r) = 1) :
    (c * b) ^ A = (c * b) ^ C := by
  set s := c * b with hs
  set x := a * r with hx'
  have xx : x * x = 1 := E.xx H
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have rx : r * x = x * r := by
    rw [hx', ← mul_assoc, ← E.com, mul_assoc]
  have cr := fun z => E.conj H z
  have h1 : s ^ A * x * s ^ B * x * s ^ C = x := by
    exact (eq_inv_of_mul_eq_one_left h).trans ix
  have h2 : s ^ (-C) * x * s ^ (-B) * x * s ^ (-A) = x := by
    have := congrArg (·⁻¹) h1
    simp only [mul_inv_rev, ix, ← zpow_neg] at this
    simpa only [mul_assoc] using this
  have rr : ∀ y w : G, r * (y * w) * r = r * y * r * (r * w * r) := fun y w => by
    calc r * (y * w) * r = r * y * (1 * w * r) := by simp only [mul_assoc, one_mul]
      _ = _ := by rw [← E.sq]; simp only [mul_assoc]
  have rxr : r * x * r = x := by rw [rx, mul_assoc, E.sq, mul_one]
  have h3 : s ^ C * x * s ^ B * x * s ^ A = x := by
    have := congrArg (fun t => r * t * r) h2
    simp only [rr, rxr, hs, cr, neg_neg] at this
    exact this
  have k1 : s ^ (A - C) * (s ^ C * x * s ^ B * x * s ^ C) = x := by
    simp only [← mul_assoc, ← zpow_add, sub_add_cancel]; exact h1
  have k2 : s ^ C * x * s ^ B * x * s ^ C * s ^ (A - C) = x := by
    rw [mul_assoc _ (s ^ C), ← zpow_add, add_sub_cancel]; exact h3
  have k3 : s ^ (A - C) * x = x * s ^ (A - C) := by
    nth_rw 1 [← k2]
    rw [← mul_assoc, k1]
  have k4 : x * s ^ (A - C) * x = s ^ (A - C) := by rw [← k3, mul_assoc, xx, mul_one]
  have k5 := E.conj_a H (A - C)
  have k6 := E.rot H xa xb xc (-(A - C)) (by
    rw [← k5]
    change x * s ^ (A - C) * x ∈ D
    rw [k4]; exact D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)
  rw [zpow_neg, inv_eq_one, zpow_sub, mul_inv_eq_one] at k6
  exact k6

variable [Finite G]

omit xa xb xc in
/-- The elements of `D`. -/
lemma Fl.form {d : G} (hd : d ∈ D) : ∃ z : ℤ, d = (c * b) ^ z ∨ d = (c * b) ^ z * r := by
  obtain ⟨j, -, h | h⟩ := mem_coset (u := 1) (x := d) H
    (by rw [QuotientGroup.eq]; simpa using D.inv_mem hd)
  · exact ⟨j, Or.inl (by rw [h, one_mul, zpow_natCast])⟩
  · refine ⟨j + 1 - n, Or.inr ?_⟩
    rw [E.eq, ← zpow_natCast (c * b) n, ← mul_assoc, ← zpow_add, sub_add_cancel, zpow_add_one,
      zpow_natCast, h, one_mul]
    simp only [mul_assoc, H.b2, mul_one]

omit xa xb xc in
lemma Fl.pt {u : G} {d : G} (hd : d ∈ D) : ∃ z : ℤ,
    ((u * d * a : G) : G ⧸ D) = (u * (c * b) ^ z * a : G) := by
  obtain ⟨z, rfl | rfl⟩ := E.form H hd
  · exact ⟨z, rfl⟩
  · refine ⟨z, ?_⟩
    rw [show u * ((c * b) ^ z * r) * a = u * (c * b) ^ z * a * r by
      simp only [mul_assoc]; rw [E.com]]
    exact QuotientGroup.mk_mul_of_mem _ E.mem

/-- **Three neighbours of each other.** If `uaD` and `u(cb)^e aD` are neighbours, then
`((cb)^e ar)³ = 1`. -/
lemma Fl.tri {u : G} {e : ℤ} (h : Nb a D ((u * a : G) : G ⧸ D) ((u * (c * b) ^ e * a : G) : G ⧸ D)) :
    a * r * (c * b) ^ e * (a * r) = (c * b) ^ (-e) * (a * r) * (c * b) ^ (-e) := by
  obtain ⟨z, h1, h2⟩ := h
  have hd := QuotientGroup.eq.1 h1.symm
  set d := (u * a)⁻¹ * z with hd'
  have hz : z = u * a * d := by rw [hd', mul_inv_cancel_left]
  have hd2 := QuotientGroup.eq.1 h2
  set d₂ := (z * a)⁻¹ * (u * (c * b) ^ e * a) with hd2'
  have k1 : a * d * a * d₂ = (c * b) ^ e * a := by
    have : z * a * d₂ = u * (c * b) ^ e * a := by rw [hd2', mul_inv_cancel_left]
    rw [hz] at this
    simp only [mul_assoc] at this ⊢
    exact mul_left_cancel this
  obtain ⟨α, d', hd3, k2⟩ : ∃ (α : ℤ) (d' : G), d' ∈ D ∧ a * (c * b) ^ α * a * d' = (c * b) ^ e * a := by
    obtain ⟨α, h | h⟩ := E.form H hd
    · exact ⟨α, d₂, hd2, by rw [← h]; exact k1⟩
    · refine ⟨α, r * d₂, D.mul_mem E.mem hd2, ?_⟩
      rw [← k1, h]
      simp only [mul_assoc]
      rw [← mul_assoc a r, E.com]; simp only [mul_assoc]
  have sg : ∀ z : ℤ, χ ((c * b) ^ z) = 1 := fun z => by rw [map_zpow, map_mul, xb, xc]; simp
  obtain ⟨β, h | h⟩ := E.form H hd3
  · have := congrArg χ k2
    rw [h, map_mul, map_mul, map_mul, map_mul, sg, sg, sg, xa] at this
    exact absurd this (by decide)
  have xx := E.xx H
  have k3 : a * r * (c * b) ^ (-α) * (a * r) * (c * b) ^ β = (c * b) ^ e * (a * r) := by
    rw [E.conj_a H, neg_neg]
    have h3 : a * (c * b) ^ α * a * (c * b) ^ β * r * r = (c * b) ^ e * a * r := by
      rw [← k2, h]; simp only [mul_assoc]
    rwa [mul_assoc _ r r, E.sq, mul_one, mul_assoc _ a r] at h3
  have k4 : (c * b) ^ (-e) * (a * r) * (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) = 1 := by
    rw [show (c * b) ^ (-e) * (a * r) * (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) =
      (c * b) ^ (-e) * (a * r * (c * b) ^ (-α) * (a * r) * (c * b) ^ β) * (a * r) by
        simp only [mul_assoc], k3, show (c * b) ^ (-e) * ((c * b) ^ e * (a * r)) * (a * r) =
        (c * b) ^ (-e) * (c * b) ^ e * (a * r * (a * r)) by simp only [mul_assoc], ← zpow_add,
      neg_add_cancel, zpow_zero, one_mul, xx]
  have k5 : (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) * (c * b) ^ (-e) * (a * r) = 1 := by
    have h3 : (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) * (c * b) ^ (-e) * (a * r) =
        ((c * b) ^ (-e) * (a * r))⁻¹ * ((c * b) ^ (-e) * (a * r) * (c * b) ^ (-α) * (a * r) *
          (c * b) ^ β * (a * r)) * ((c * b) ^ (-e) * (a * r)) := by group
    rw [h3, k4]; group
  have k6 := E.eq3 H xa xb xc k4
  have k7 := E.eq3 H xa xb xc k5
  rw [k7, ← k6] at k4
  -- `(s⁻ᵉ x)³ = 1`
  have k8 : (c * b) ^ (-e) * (a * r) * (c * b) ^ (-e) * ((a * r) * (c * b) ^ (-e) * (a * r)) = 1 := by
    simpa only [mul_assoc] using k4
  have k9 : a * r * (c * b) ^ (-e) * (a * r) * (a * r * (c * b) ^ e * (a * r)) = 1 := by
    rw [show a * r * (c * b) ^ (-e) * (a * r) * (a * r * (c * b) ^ e * (a * r)) =
      a * r * ((c * b) ^ (-e) * (a * r * (a * r)) * (c * b) ^ e) * (a * r) by simp only [mul_assoc],
      xx, mul_one, ← zpow_add, neg_add_cancel, zpow_zero, mul_one, xx]
  exact (eq_inv_of_mul_eq_one_right k9).trans (eq_inv_of_mul_eq_one_left k8).symm

omit [Finite G] xa xb xc in
/-- The hexagon relation in this form. -/
lemma Fl.tri_n : a * r * (c * b) ^ (n : ℤ) * (a * r) =
    (c * b) ^ (-(n : ℤ)) * (a * r) * (c * b) ^ (-(n : ℤ)) := by
  have hb : b = (c * b) ^ (-(n : ℤ)) * r := by
    rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h1 := H.braid
  have h2 : a * ((c * b) ^ (-(n : ℤ)) * r) * a =
      (c * b) ^ (-(n : ℤ)) * r * a * ((c * b) ^ (-(n : ℤ)) * r) := by rw [← hb]; exact h1
  rw [E.conj_a H]
  have h3 := congrArg (· * r) h2
  calc a * (c * b) ^ (-(n : ℤ)) * a = a * ((c * b) ^ (-(n : ℤ)) * r) * a * r := by
        simp only [mul_assoc]; rw [E.com, ← mul_assoc r r, E.sq, one_mul]
    _ = _ := h3
    _ = _ := by
        rw [mul_assoc _ r a, ← E.com]; simp only [mul_assoc, E.sq, mul_one]

end algebra

/-- The structure of `D ∩ aDa` if it contains just one element that is not a power of `bc`. -/
lemma exists_fl [Finite G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hr : r ∈ D) (hrot : r ∉ Subgroup.zpowers (b * c)) (har : a * r * a ∈ D)
    (hrb : r ≠ b) (h0 : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ D → x = 1) :
    ∃ n, Fl a b c D χ r n := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have cb : ∀ j : ℕ, (c * b) ^ j ∈ Subgroup.zpowers (b * c) := fun j => by
    refine Subgroup.pow_mem _ ?_ j
    rw [show c * b = (b * c)⁻¹ by rw [mul_inv_rev, ib, ic]]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have form : ∀ x ∈ D, ∃ j < orderOf (c * b), x = (c * b) ^ j ∨ x = (c * b) ^ j * c := by
    intro x hx
    obtain ⟨j, hj, h⟩ := mem_coset (u := 1) (x := x) H
      (by rw [QuotientGroup.eq]; simpa using D.inv_mem hx)
    exact ⟨j, hj, by simpa only [one_mul] using h⟩
  have rot : ∀ x ∈ D, χ x = 1 → a * x * a ∈ D → x = 1 := by
    intro x hx h h'
    obtain ⟨j, -, rfl | rfl⟩ := form x hx
    · exact h0 _ (cb j) h'
    · rw [map_mul, map_pow, map_mul, xb, xc] at h; simp at h
  have sr : χ r = -1 := by
    refine (Int.units_eq_one_or (χ r)).resolve_left fun h => ?_
    rw [rot r hr h har] at hrot
    exact hrot (one_mem _)
  have aa : ∀ x y : G, a * x * a * (a * y * a) = a * (x * y) * a := fun x y => by
    simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul]
  have sq : r * r = 1 := rot _ (D.mul_mem hr hr) (by rw [map_mul, sr]; decide)
    (by rw [← aa]; exact D.mul_mem har har)
  have only : ∀ x ∈ D, a * x * a ∈ D → x = 1 ∨ x = r := by
    intro x hx h
    rcases Int.units_eq_one_or (χ x) with h1 | h1
    · exact Or.inl (rot x hx h1 h)
    · have := rot _ (D.mul_mem hx hr) (by rw [map_mul, sr, h1]; decide)
        (by rw [← aa]; exact D.mul_mem h har)
      right
      rw [← mul_one x, ← sq, ← mul_assoc, this, one_mul]
  have com : a * r = r * a := by
    have h1 : a * (a * r * a) * a = r := by
      simp only [mul_assoc]; rw [H.a2, mul_one, ← mul_assoc, H.a2, one_mul]
    rcases only _ har (by rw [h1]; exact hr) with h | h
    · have := congrArg χ h
      rw [map_mul, map_mul, xa, sr, map_one] at this
      exact absurd this (by decide)
    · have := congrArg (· * a) h
      simpa only [mul_assoc, H.a2, mul_one] using this
  have rb := I.bc
  obtain ⟨j, hj, h | h⟩ := form r hr
  · exact absurd (by rw [h]; exact cb j) hrot
  have m0 := orderOf_pos (c * b)
  have h' : r = (c * b) ^ (j + 1) * b := by rw [h, pow_succ]; simp only [mul_assoc, H.b2, mul_one]
  have hj1 : j + 1 < orderOf (c * b) := by
    refine lt_of_le_of_ne hj fun h1 => ?_
    rw [h1, pow_orderOf_eq_one, one_mul] at h'
    exact hrb h'
  exact ⟨j + 1, hr, sr, com, sq, only, h', by omega, hj1⟩

end EvenRefl
